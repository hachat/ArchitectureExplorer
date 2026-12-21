import DspKb.Block
import DspKb.FIR
/-
  Part 25: Dependence graphs and systolic mapping, Parhi §1.4.4 (printed p. 39 [pdf 56]) and Ch. 7,
  §7.2–7.4 (printed p. 189–205 [pdf 204–220]).

  Book, §1.4.4, p. 39: "A dependence graph (DG) is a directed graph that shows the dependence of the computations
  in an algorithm. The nodes in a DG represent computations and the edges represent precedence constraints among
  nodes. In a DG, a new node is created whenever a new computation is called for in the algorithm (program) and no
  node in a DG is ever reused on a single computation basis." Unlike a DFG, a DG covers all iterations and has no
  delay elements.

  Book, §7.2, p. 190: a DG is *regular* if the presence of an edge in a certain direction at any node implies an
  edge in the same direction at all nodes. The FIR filter y(n) = Σ_j w_j x(n − j) has the regular 2D DG of Fig. 7.2
  with three fundamental edges: weight [1 0]ᵀ, input [0 1]ᵀ and result [1 −1]ᵀ. Node (i, j) multiplies w_j by
  x(i) and adds the product into y(i + j).

  Linear mapping (p. 191–192): projection vector d, processor space vector p and scheduling vector s; node I runs
  on processor pᵀI at time sᵀI. Feasibility: pᵀd = 0 (7.2) and sᵀd ≠ 0 (7.3); an edge e of the DG becomes a link
  of pᵀe processors with sᵀe delays; HUE = 1/|sᵀd|. Scheduling inequality (7.16)/(7.20): S_Y ≥ S_X + T_X.

  Contents
  * `DepGraph`: a DG (computations, precedence edges, no delays), paths, schedules (7.16); a schedule with
    positive computation times proves the DG acyclic (`DepGraph.acyclic_of_schedule`).
  * `ofGDFG`: the DG of a DFG unrolled over K iterations, (u, n) → (v, n + w); a periodic schedule
    T·n + t(v) respects it iff t(u) + T_u ≤ t(v) + T·w on every DFG edge (`ofGDFG_periodic_iff`).
  * Regular 2D DGs, the FIR DG of Fig. 7.2 and its correctness: accumulating along the result edge [1 −1]ᵀ gives
    the FIR output (`firDG_correct`, = `firSpec`, any number of taps).
  * `Mapping` (d, p, s): feasibility, processor/time of a node, edge mapping, HUE; a feasible mapping never puts two
    nodes on one processor at the same time (`Mapping.injective`), every edge maps to the same link everywhere
    (`Mapping.edge_uniform`), nodes along d share a processor and are |sᵀd| apart (`proc_along`, `time_along`).
  * The FIR systolic designs B1, B2, F, R1, R2, dual R2, W1, W2, dual W2 (§7.3) and Example 7.4.1 with their
    edge-mapping Tables 7.1–7.8 and HUE, checked by `decide` (`table71` …, `designs_feasible`), and the scheduling
    inequalities of Example 7.4.1 with the minimal linear schedule s = (9, 1) (`ex741_*`).
-/
namespace DSP
namespace DG

/-! ## Dependence graphs (§1.4.4) -/

/-- A dependence graph: precedence edges between computations; no delays, every computation appears once. -/
structure DepGraph (α : Type) where
  edges : List (α × α)

namespace DepGraph
variable {α : Type} (G : DepGraph α)

/-- A chain of one or more precedence edges from `u` to `v`. -/
inductive Path : α → α → Prop
  | edge {u v : α} : (u, v) ∈ G.edges → Path u v
  | cons {u v w : α} : (u, v) ∈ G.edges → Path v w → Path u w

/-- Scheduling inequality (7.16): S_Y ≥ S_X + T_X on every edge X → Y (T_X = time to compute X). -/
def Respects (S : α → Int) (T : α → Nat) : Prop := ∀ e ∈ G.edges, S e.1 + T e.1 ≤ S e.2

/-- Along any path of a respected DG the schedule strictly increases when computations take time. -/
theorem path_lt (S : α → Int) (T : α → Nat) (h : G.Respects S T) (hT : ∀ a, 0 < T a) {u v : α}
    (p : G.Path u v) : S u < S v := by
  induction p with
  | @edge a b he => have h1 := h _ he; have h2 := hT a; simp only at h1; omega
  | @cons a b c he _ ih => have h1 := h _ he; have h2 := hT a; simp only at h1; omega

/-- A DG that admits a schedule (positive computation times) has no cycle. -/
theorem acyclic_of_schedule (S : α → Int) (T : α → Nat) (h : G.Respects S T) (hT : ∀ a, 0 < T a) (v : α) :
    ¬ G.Path v v := fun p => by have := G.path_lt S T h hT p; omega

end DepGraph

/-! ## The DG of a DFG: all iterations, no delays -/

/-- The DG of a DFG over K iterations: node (v, n) is iteration n of v; the edge u → v with w delays becomes
    (u, n) → (v, n + w) (the delay is replaced by an iteration offset). -/
def ofGDFG {α : Type} (G : GDFG α) (nodes : List Nat) (K : Nat) : DepGraph (Nat × Nat) where
  edges := nodes.flatMap fun v => (G.ins v).flatMap fun e => (List.range K).map fun n => ((e.1, n), (v, n + e.2))

/-- A DG edge reads exactly the DFG's delayed signal: node (v, m) uses the value of (u, m − w), which is
    `delay w (s u) m` (zero before the first iteration). -/
theorem ofGDFG_reads (s : Signal Int) (w m : Nat) (h : w ≤ m) : delay w s m = s (m - w) := by
  simp [delay, Nat.not_lt.mpr h]

/-- Periodic schedules: iteration n of v at T·n + t(v) respects the DG of the DFG iff every DFG edge u → v with
    w delays satisfies t(u) + T_u ≤ t(v) + T·w (the iteration period T must cover every loop, §2.3). -/
theorem ofGDFG_periodic_iff {α : Type} (G : GDFG α) (nodes : List Nat) (K : Nat) (hK : 0 < K) (T : Int) (t : Nat → Int)
    (Tc : Nat → Nat) :
    (ofGDFG G nodes K).Respects (fun a => T * a.2 + t a.1) (fun a => Tc a.1) ↔
      ∀ v ∈ nodes, ∀ e ∈ G.ins v, t e.1 + Tc e.1 ≤ t v + T * e.2 := by
  constructor
  · intro h v hv e he
    have := h ((e.1, 0), (v, 0 + e.2)) (by
      simp only [ofGDFG, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨v, hv, e, he, 0, hK, rfl⟩)
    simp only [Nat.zero_add, Int.natCast_zero, Int.mul_zero, Int.zero_add] at this
    omega
  · intro h x hx
    simp only [ofGDFG, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨v, hv, e, he, n, _, rfl⟩ := hx
    have := h v hv e he
    simp only [Int.natCast_add, Int.mul_add]
    omega

/-! ## Regular 2D dependence graphs and linear mapping (§7.2) -/

/-- A node index (i, j) of a 2D DG, and also a 2D vector (edge, d, p, s). -/
abbrev Idx := Int × Int

def dot (a b : Idx) : Int := a.1 * b.1 + a.2 * b.2
def add (a b : Idx) : Idx := (a.1 + b.1, a.2 + b.2)
def smul (k : Int) (a : Idx) : Idx := (k * a.1, k * a.2)

theorem dot_add (a b c : Idx) : dot a (add b c) = dot a b + dot a c := by
  simp only [dot, add]; grind

theorem dot_smul (a b : Idx) (k : Int) : dot a (smul k b) = k * dot a b := by
  simp only [dot, smul]; grind

/-- A regular 2D DG: a finite list of index points and the fundamental edges; the same edges leave every node
    (they are kept when the target is a node too). -/
structure Regular where
  pts : List Idx
  fund : List Idx

def Regular.toDG (R : Regular) : DepGraph Idx where
  edges := R.pts.flatMap fun I => (R.fund.filter fun e => add I e ∈ R.pts).map fun e => (I, add I e)

/-- Linear mapping: projection vector d, processor space vector p, scheduling vector s (p. 191). -/
structure Mapping where
  d : Idx
  p : Idx
  s : Idx
deriving DecidableEq, Repr

namespace Mapping
variable (m : Mapping)

/-- Feasible (7.2), (7.3): pᵀd = 0, sᵀd ≠ 0, and p ≠ 0 (a 1D processor axis). -/
def Feasible : Prop := dot m.p m.d = 0 ∧ dot m.s m.d ≠ 0 ∧ m.p ≠ (0, 0)
instance : Decidable m.Feasible := by unfold Feasible; exact inferInstance

/-- Processor and time of node I: pᵀI and sᵀI. -/
def proc (I : Idx) : Int := dot m.p I
def time (I : Idx) : Int := dot m.s I

/-- Edge mapping (Tables 7.1–7.8): an edge e becomes a link of pᵀe processors with sᵀe delays. -/
def edgeMap (e : Idx) : Int × Int := (dot m.p e, dot m.s e)

/-- HUE = 1/|sᵀd|; we keep the denominator |sᵀd|. -/
def hueDen : Nat := (dot m.s m.d).natAbs

/-- Every edge maps to the same link at every node: this is what makes the array systolic. -/
theorem edge_uniform (I e : Idx) :
    m.proc (add I e) = m.proc I + (m.edgeMap e).1 ∧ m.time (add I e) = m.time I + (m.edgeMap e).2 :=
  ⟨dot_add _ _ _, dot_add _ _ _⟩

/-- Nodes displaced by multiples of d run on the same processor (7.2) … -/
theorem proc_along (h : dot m.p m.d = 0) (I : Idx) (k : Int) : m.proc (add I (smul k m.d)) = m.proc I := by
  simp only [proc, dot_add, dot_smul, h, Int.mul_zero, Int.add_zero]

/-- … and k·sᵀd time units apart, so a processor is busy once every |sᵀd| clocks: HUE = 1/|sᵀd|. -/
theorem time_along (I : Idx) (k : Int) : m.time (add I (smul k m.d)) = m.time I + k * dot m.s m.d := by
  simp only [time, dot_add, dot_smul]

/-- A feasible mapping is one-to-one on the DG: no two computations share a processor and a time step. -/
theorem injective (hf : m.Feasible) (I J : Idx) (hp : m.proc I = m.proc J) (ht : m.time I = m.time J) : I = J := by
  rcases m with ⟨⟨d1, d2⟩, ⟨p1, p2⟩, ⟨s1, s2⟩⟩
  obtain ⟨hpd, hsd, hp0⟩ := hf
  obtain ⟨i1, i2⟩ := I; obtain ⟨j1, j2⟩ := J
  simp only [proc, time, dot] at *
  -- det [p; s] ≠ 0: otherwise s ∥ p and sᵀd = 0
  have hdet : p1 * s2 - p2 * s1 ≠ 0 := by
    intro h0
    apply hsd
    have e1 : (s1 * d1 + s2 * d2) * p1 = 0 := by grind
    have e2 : (s1 * d1 + s2 * d2) * p2 = 0 := by grind
    rcases Int.mul_eq_zero.mp e1 with h | h
    · exact h
    · rcases Int.mul_eq_zero.mp e2 with h' | h'
      · exact h'
      · exact absurd (by rw [h, h']) hp0
  have a1 : (p1 * s2 - p2 * s1) * (i1 - j1) = 0 := by grind
  have a2 : (p1 * s2 - p2 * s1) * (i2 - j2) = 0 := by grind
  have b1 := (Int.mul_eq_zero.mp a1).resolve_left hdet
  have b2 := (Int.mul_eq_zero.mp a2).resolve_left hdet
  simp only [Prod.mk.injEq]; omega

/-- A linear schedule with sᵀe ≥ T on every fundamental edge respects the DG (7.16) with computation time T. -/
theorem respects (R : Regular) (T : Nat) (h : ∀ e ∈ R.fund, (T : Int) ≤ dot m.s e) :
    R.toDG.Respects m.time (fun _ => T) := by
  intro x hx
  simp only [Regular.toDG, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  obtain ⟨I, _, e, ⟨he, _⟩, rfl⟩ := hx
  have := h e he
  simp only [time, dot_add]; omega

end Mapping

/-! ## The FIR dependence graph (Fig. 7.2) and its correctness -/

/-- Fundamental edges of the FIR DG: weight [1 0]ᵀ, input [0 1]ᵀ, result [1 −1]ᵀ (Example 7.2.1). -/
def firFund : List Idx := [(1, 0), (0, 1), (1, -1)]

/-- The FIR DG with N taps over K input samples: nodes (i, j), 0 ≤ i < K, 0 ≤ j < N. -/
def firDG (N K : Nat) : Regular where
  pts := (List.range K).flatMap fun (i : Nat) => (List.range N).map fun (j : Nat) => ((i : Int), (j : Int))
  fund := firFund

/-- What node (i, j) adds into y(i + j): w_j · x(i); written at output time n = i + j as w_j · x(n − j). -/
def firTerm (b : List Int) (x : Signal Int) (n j : Nat) : Int := coeffs b j * delay j x n

/-- The index of the m-th node visited by y(n) along the result edge, starting at the top tap j = N − 1. -/
def firAccIdx (N n m : Nat) : Idx := ((n : Int) - (N - 1 - m : Nat), ((N - 1 - m : Nat) : Int))

/-- Consecutive nodes of the accumulation differ by the result edge [1 −1]ᵀ. -/
theorem firAccIdx_step (N n m : Nat) (hm : m + 1 < N) : firAccIdx N n (m + 1) = add (firAccIdx N n m) (1, -1) := by
  simp only [firAccIdx, add, Prod.mk.injEq]; omega

/-- The value carried by the result edge after m nodes: Σ over the m highest taps. -/
def firAcc (b : List Int) (x : Signal Int) (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => firAcc b x n m + firTerm b x n (b.length - 1 - m)

theorem sumTo_reverse (L : Nat) (f : Nat → Int) : sumTo L (fun k => f (L - 1 - k)) = sumTo L f := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih =>
    rw [sumTo_succ, sumTo_succ_front]
    have h1 : sumTo L (fun k => f (L + 1 - 1 - k)) = sumTo L (fun i => f (i + 1)) := by
      rw [← ih (fun i => f (i + 1))]
      exact sumTo_congr _ _ _ (fun k hk => by congr 1; omega)
    rw [h1]; simp only [Nat.add_sub_cancel, Nat.sub_self]; exact Int.add_comm _ _

/-- **The FIR DG computes the FIR filter** (Fig. 7.2): the result leaving the last node (j = 0) of the
    accumulation of y(n) along [1 −1]ᵀ is Σ_j w_j x(n − j), for any number of taps. -/
theorem firDG_correct (b : List Int) (x : Signal Int) (n : Nat) : firAcc b x n b.length = firSpec b x n := by
  have h : ∀ m, firAcc b x n m = sumTo m (fun k => firTerm b x n (b.length - 1 - k)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [firAcc, ih, sumTo_succ]
  rw [h, sumTo_reverse]; rfl

/-! ## FIR systolic designs (§7.3) and Example 7.4.1 -/

/-- A systolic design: a mapping and the fundamental edges as used (an edge with no precedence constraint, or
    the result edge by associativity, may be reversed to make sᵀe ≥ 0, p. 198). -/
structure Design where
  m : Mapping
  edges : List Idx
deriving Repr

namespace Design
variable (D : Design)
/-- Edge mapping table: (pᵀe, sᵀe) for weight, input, result. -/
def table : List (Int × Int) := D.edges.map D.m.edgeMap
/-- Causal: no link needs negative delays. -/
def Causal : Prop := ∀ e ∈ D.edges, 0 ≤ dot D.m.s e
instance : Decidable D.Causal := by unfold Causal; exact inferInstance
/-- Each used edge is a fundamental FIR edge or its reverse. -/
def UsesFIREdges : Prop := D.edges.length = 3 ∧ ∀ k : Fin 3,
  D.edges[k]? = firFund[k]? ∨ D.edges[k]? = (firFund[k]?).map (smul (-1))
instance : Decidable D.UsesFIREdges := by unfold UsesFIREdges; exact inferInstance
end Design

/-- B1: broadcast inputs, move results, weights stay (7.5). -/
def B1 : Design := ⟨⟨(1, 0), (0, 1), (1, 0)⟩, firFund⟩
/-- B2: broadcast inputs, move weights, results stay (7.7). -/
def B2 : Design := ⟨⟨(1, -1), (1, 1), (1, 0)⟩, firFund⟩
/-- F: fan-in results, move inputs, weights stay (7.9). -/
def F : Design := ⟨⟨(1, 0), (0, 1), (1, 1)⟩, firFund⟩
/-- R1: results stay, inputs and weights move in opposite directions (7.10); input edge reversed. -/
def R1 : Design := ⟨⟨(1, -1), (1, 1), (1, -1)⟩, [(1, 0), (0, -1), (1, -1)]⟩
/-- R2: results stay, inputs and weights move in the same direction at different speeds (7.11), (7.12). -/
def R2 : Design := ⟨⟨(1, -1), (1, 1), (2, 1)⟩, firFund⟩
/-- Dual R2 (7.12); result edge reversed. -/
def dualR2 : Design := ⟨⟨(1, -1), (1, 1), (1, 2)⟩, [(1, 0), (0, 1), (-1, 1)]⟩
/-- W1: weights stay, inputs and results move in opposite directions (7.13). -/
def W1 : Design := ⟨⟨(1, 0), (0, 1), (2, 1)⟩, firFund⟩
/-- W2: weights stay, inputs and results move in the same direction (7.14); result edge reversed. -/
def W2 : Design := ⟨⟨(1, 0), (0, 1), (1, 2)⟩, [(1, 0), (0, 1), (-1, 1)]⟩
/-- Dual W2 (7.14); input and result edges reversed (Table 7.7). -/
def dualW2 : Design := ⟨⟨(1, 0), (0, 1), (1, -1)⟩, [(1, 0), (0, -1), (1, -1)]⟩
/-- Example 7.4.1: s = (9, 1) from the scheduling inequalities, d = (1, −1), p = (1, 1) (Fig. 7.16). -/
def ex741 : Design := ⟨⟨(1, -1), (1, 1), (9, 1)⟩, firFund⟩

def designs : List Design := [B1, B2, F, R1, R2, dualR2, W1, W2, dualW2, ex741]

/-- Every design of §7.3 and Example 7.4.1 is feasible (7.2), (7.3), causal, and uses the FIR edges. -/
theorem designs_feasible : ∀ D ∈ designs, D.m.Feasible ∧ D.Causal ∧ D.UsesFIREdges := by decide

/-- Table 7.1 (B1), as (pᵀe, sᵀe) for weight, input, result. -/
theorem table71 : B1.table = [(0, 1), (1, 0), (-1, 1)] := by decide
/-- Table 7.2 (B2). -/
theorem table72 : B2.table = [(1, 1), (1, 0), (0, 1)] := by decide
/-- Table 7.3 (F). -/
theorem table73 : F.table = [(0, 1), (1, 1), (-1, 0)] := by decide
/-- Table 7.4 (R1). -/
theorem table74 : R1.table = [(1, 1), (-1, 1), (0, 2)] := by decide
/-- Table 7.5 (R2 and dual R2). -/
theorem table75 : R2.table = [(1, 2), (1, 1), (0, 1)] ∧ dualR2.table = [(1, 1), (1, 2), (0, 1)] := by decide
/-- Table 7.6 (W1). -/
theorem table76 : W1.table = [(0, 2), (1, 1), (-1, 1)] := by decide
/-- Table 7.7 (W2 and dual W2). -/
theorem table77 : W2.table = [(0, 1), (1, 2), (1, 1)] ∧ dualW2.table = [(0, 1), (-1, 1), (-1, 2)] := by decide
/-- Table 7.8 (Example 7.4.1). -/
theorem table78 : ex741.table = [(1, 9), (1, 1), (0, 8)] := by decide

/-- Hardware utilization efficiency 1/|sᵀd| of each design: 1 except R1, W1 (1/2) and Example 7.4.1 (1/8). -/
theorem designs_hue : designs.map (fun D => D.m.hueDen) = [1, 1, 1, 2, 1, 1, 2, 1, 1, 8] := by decide

/-- Inputs are broadcast in B1 and B2 (sᵀe = 0 with pᵀe ≠ 0 for the input edge); results are fanned in in F. -/
theorem broadcast_fanin : B1.m.edgeMap (0, 1) = (1, 0) ∧ B2.m.edgeMap (0, 1) = (1, 0) ∧ F.m.edgeMap (1, -1) = (-1, 0) := by
  decide

/-! ### Scheduling inequalities (§7.4.1, Example 7.4.1) -/

/-- An edge of the reduced dependence graph (RDG): from variable src to dst, displacement e, and the time T to
    compute the source and communicate. -/
structure RDGEdge where
  src : Nat
  dst : Nat
  e : Idx
  T : Nat

/-- Scheduling inequality (7.20) for affine schedules S_X = sᵀI + γ_X: sᵀe + γ_Y − γ_X ≥ T_X. -/
def SchedOK (s : Idx) (γ : Nat → Int) (E : List RDGEdge) : Prop := ∀ x ∈ E, (x.T : Int) ≤ dot s x.e + γ x.dst - γ x.src

/-- RDG of the FIR filter (Fig. 7.15) with variables W = 0, X = 1, Y = 2 and T_mult = 5, T_add = 2, T_com = 1
    (Example 7.4.1, p. 204): W → W, X → X, W → Y, X → Y and Y → Y. -/
def ex741RDG : List RDGEdge :=
  [⟨0, 0, (1, 0), 1⟩, ⟨1, 1, (0, 1), 1⟩, ⟨0, 2, (0, 0), 0⟩, ⟨1, 2, (0, 0), 0⟩, ⟨2, 2, (1, -1), 8⟩]

/-- s = (9, 1) satisfies the linear scheduling inequalities (7.23). -/
theorem ex741_sched : SchedOK (9, 1) (fun _ => 0) ex741RDG := by
  intro x hx; simp only [ex741RDG, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every linear schedule satisfies s₂ ≥ 1 and s₁ ≥ s₂ + 8, so s = (9, 1) is the least s₁ + s₂. -/
theorem ex741_min (s : Idx) (h : SchedOK s (fun _ => 0) ex741RDG) : 1 ≤ s.2 ∧ s.2 + 8 ≤ s.1 ∧ 10 ≤ s.1 + s.2 := by
  have h2 := h _ (by simp [ex741RDG] : (⟨1, 1, (0, 1), 1⟩ : RDGEdge) ∈ ex741RDG)
  have h5 := h _ (by simp [ex741RDG] : (⟨2, 2, (1, -1), 8⟩ : RDGEdge) ∈ ex741RDG)
  simp only [dot] at h2 h5; omega

end DG
end DSP
