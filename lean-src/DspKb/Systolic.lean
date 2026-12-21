import DspKb.Dependence
/-
  Part 26: systolic arrays at clock level, 2D arrays for matrix multiplication and DGs with delays,
  Parhi Ch. 7, §7.3–7.6 (printed p. 193–212 [pdf 208–227]).

  `Dependence.lean` proved the *mapping* facts (feasibility, edge tables, HUE). This file proves that the array the
  mapping produces actually *computes* the algorithm, clock by clock:

  * `Exec`: the execution of a projected DG. Node I runs on processor proc I at clock time I; link k into
    processor q comes from processor src k q through lat k registers (lat k = sᵀe; 0 = broadcast/fan-in wire).
    `Exec.Run arr` says that a function arr : processor → clock → value obeys the processor equations at every
    scheduled (processor, clock): the cell applies its operation to what its input links carry, and a link whose
    producer is idle at that clock carries what the host feeds there.
  * `Exec.run_correct`: if the space-time map is one-to-one (`Mapping.injective`), links are uniform
    (`Mapping.edge_uniform`), the host feeds the DG boundary values and the DG is acyclic (a ranking), then EVERY
    run outputs, at processor proc I and clock time I, the value of node I of the DG. `Exec.run_exists`: such a run
    exists. Dimension-free: the same theorem serves 1D arrays (FIR, Q = ℤ) and 2D arrays (matrix product, Q = ℤ²).
  * FIR (§7.3): the regular FIR DG with every edge orientation used by the book (input or result edge reversed,
    p. 198) has the closed-form node values `firNode`; `firArray_correct`: every run of the array of any feasible
    design with those edges outputs y(n) = firSpec b x n, any taps, any n < K. `designs_compute_fir`: this holds for
    all ten designs B1, B2, F, R1, R2, dual R2, W1, W2, dual W2 and Example 7.4.1.
  * Matrix product (§7.5, Figs. 7.17–7.20): 3D DG, `matDG_node` (c accumulates Σₜ A(i,t)·B(t,j)), 3D mappings
    (d, Pᵀ, s) with `Mapping3.injective` (det [Pᵀ; sᵀ] ≠ 0 follows from Pᵀd = 0, sᵀd ≠ 0, rank Pᵀ = 2),
    `matArray_correct`: every feasible 3D mapping gives a 2D array that computes C = AB. Solutions 1–6 feasible,
    Table 7.9 by `decide`. Book errata: Solution 2 and Solution 7 as printed have Pᵀd ≠ 0 (`sol2_printed_bad`,
    `sol7_printed_bad`); the corrected Solution 2 matches Table 7.9.
  * DGs with delays (§7.6): iteration l of node I runs at sᵀI + l·N′·|sᵀd|; an edge with w delays is met for all
    iterations iff sᵀe + w·N′·|sᵀd| ≥ T_x, eq. (7.24) (`delaySched_iff`). Example 7.6.1 and Table 7.10.
-/
namespace DSP
namespace DG

open Classical

/-! ## Clock-level execution of a projected dependence graph -/

/-- A DG mapped onto processors: `K` incoming edges per node. -/
structure Exec (ι Q V : Type) (K : Nat) where
  /-- The nodes of the DG (a finite or infinite index set). -/
  mem : ι → Prop
  /-- Processor and clock of node I (pᵀI and sᵀI). -/
  proc : ι → Q
  time : ι → Int
  /-- Source of the k-th incoming edge of node I (I − eₖ). -/
  pred : Fin K → ι → ι
  /-- The physical link: processor that feeds link k of processor q (q − pᵀeₖ), and its registers (sᵀeₖ). -/
  src : Fin K → Q → Q
  lat : Fin K → Int
  /-- The node operation, given the values arriving on its K edges. -/
  f : ι → (Fin K → V) → V

namespace Exec
variable {ι Q V : Type} {K : Nat} (E : Exec ι Q V K)

/-- Some node is scheduled on processor q at clock t. -/
def Sched (q : Q) (t : Int) : Prop := ∃ I, E.mem I ∧ E.proc I = q ∧ E.time I = t

/-- What link k into processor q carries at clock t: the producer's output lat k clocks ago, or the host feed if
    the producer was idle then. -/
noncomputable def link (arr : Q → Int → V) (feed : Fin K → Q → Int → V) (k : Fin K) (q : Q) (t : Int) : V :=
  if E.Sched (E.src k q) (t - E.lat k) then arr (E.src k q) (t - E.lat k) else feed k q t

/-- Clock-level processor equations: at every scheduled (processor, clock) the cell applies its operation to its
    input links. -/
def Run (arr : Q → Int → V) (feed : Fin K → Q → Int → V) : Prop :=
  ∀ I, E.mem I → arr (E.proc I) (E.time I) = E.f I (fun k => E.link arr feed k (E.proc I) (E.time I))

/-- DG semantics: each node applies its operation to its predecessors' values, or to boundary values where the
    predecessor is outside the DG. -/
def Solves (V' : ι → V) (bnd : Fin K → ι → V) : Prop :=
  ∀ I, E.mem I → V' I = E.f I (fun k => if E.mem (E.pred k I) then V' (E.pred k I) else bnd k I)

/-- The space-time map is one-to-one on the whole index space (`Mapping.injective`). -/
def Injective : Prop := ∀ I J, E.proc I = E.proc J → E.time I = E.time J → I = J

/-- Every edge maps to the same link everywhere (`Mapping.edge_uniform`). -/
def Uniform : Prop := ∀ k I, E.proc (E.pred k I) = E.src k (E.proc I) ∧ E.time (E.pred k I) = E.time I - E.lat k

/-- The host feeds the DG boundary values at the right processor and clock. -/
def Feeds (feed : Fin K → Q → Int → V) (bnd : Fin K → ι → V) : Prop :=
  ∀ k I, E.mem I → ¬ E.mem (E.pred k I) → feed k (E.proc I) (E.time I) = bnd k I

/-- The DG is acyclic: a ranking that decreases along every internal edge. -/
def Ranked (μ : ι → Nat) : Prop := ∀ k I, E.mem I → E.mem (E.pred k I) → μ (E.pred k I) < μ I

/-- What arrives on link k at node I's processor and clock is exactly the DG input of edge k. -/
theorem link_eq (hinj : E.Injective) (hu : E.Uniform) (arr : Q → Int → V) (feed : Fin K → Q → Int → V)
    (bnd : Fin K → ι → V) (hf : E.Feeds feed bnd) (k : Fin K) (I : ι) (hI : E.mem I) :
    E.link arr feed k (E.proc I) (E.time I) =
      if E.mem (E.pred k I) then arr (E.proc (E.pred k I)) (E.time (E.pred k I)) else bnd k I := by
  obtain ⟨hp, ht⟩ := hu k I
  unfold link
  by_cases hm : E.mem (E.pred k I)
  · rw [if_pos ⟨_, hm, hp, ht⟩, if_pos hm, hp, ht]
  · rw [if_neg hm]
    have hs : ¬ E.Sched (E.src k (E.proc I)) (E.time I - E.lat k) := by
      rintro ⟨J, hJ, hJp, hJt⟩
      have := hinj J (E.pred k I) (by rw [hJp, hp]) (by rw [hJt, ht])
      exact hm (this ▸ hJ)
    rw [if_neg hs]; exact hf k I hI hm

/-- **Systolic array correctness.** Every clock-level run of the array outputs, at processor pᵀI and clock sᵀI, the
    value of DG node I. -/
theorem run_correct (hinj : E.Injective) (hu : E.Uniform) (μ : ι → Nat) (hμ : E.Ranked μ)
    (arr : Q → Int → V) (feed : Fin K → Q → Int → V) (bnd : Fin K → ι → V) (hf : E.Feeds feed bnd)
    (hrun : E.Run arr feed) (V' : ι → V) (hV : E.Solves V' bnd) :
    ∀ I, E.mem I → arr (E.proc I) (E.time I) = V' I := by
  suffices h : ∀ m, ∀ I, μ I < m → E.mem I → arr (E.proc I) (E.time I) = V' I from
    fun I hI => h _ I (Nat.lt_succ_self _) hI
  intro m
  induction m with
  | zero => intro I h; omega
  | succ m ih =>
    intro I hlt hI
    rw [hrun I hI, hV I hI]
    congr 1; funext k
    rw [E.link_eq hinj hu arr feed bnd hf k I hI]
    by_cases hm : E.mem (E.pred k I)
    · rw [if_pos hm, if_pos hm]; exact ih _ (by have := hμ k I hI hm; omega) hm
    · rw [if_neg hm, if_neg hm]

/-- The run that reads the DG values off the space-time map exists (and by `run_correct` it is the only one on
    scheduled points). -/
noncomputable def canonical (V' : ι → V) (d : V) : Q → Int → V :=
  fun q t => if h : E.Sched q t then V' (Classical.choose h) else d

theorem canonical_at (hinj : E.Injective) (V' : ι → V) (d : V) (I : ι) (hI : E.mem I) :
    E.canonical V' d (E.proc I) (E.time I) = V' I := by
  have hs : E.Sched (E.proc I) (E.time I) := ⟨I, hI, rfl, rfl⟩
  unfold canonical; rw [dif_pos hs]
  obtain ⟨_, hp, ht⟩ := Classical.choose_spec hs
  rw [hinj _ _ hp ht]

theorem run_exists (hinj : E.Injective) (hu : E.Uniform) (feed : Fin K → Q → Int → V) (bnd : Fin K → ι → V)
    (hf : E.Feeds feed bnd) (V' : ι → V) (hV : E.Solves V' bnd) (d : V) : E.Run (E.canonical V' d) feed := by
  intro I hI
  rw [E.canonical_at hinj V' d I hI, hV I hI]
  congr 1; funext k
  rw [E.link_eq hinj hu _ feed bnd hf k I hI]
  by_cases hm : E.mem (E.pred k I)
  · rw [if_pos hm, if_pos hm, E.canonical_at hinj V' d _ hm]
  · rw [if_neg hm, if_neg hm]

/-- A host feed that supplies, at the processor and clock of node I, the boundary value of node I. -/
noncomputable def hostFeed (bnd : Fin K → ι → V) (d : V) : Fin K → Q → Int → V :=
  fun k q t => if h : ∃ I, E.proc I = q ∧ E.time I = t then bnd k (Classical.choose h) else d

theorem hostFeed_feeds (hinj : E.Injective) (bnd : Fin K → ι → V) (d : V) : E.Feeds (E.hostFeed bnd d) bnd := by
  intro k I _ _
  have hs : ∃ J, E.proc J = E.proc I ∧ E.time J = E.time I := ⟨I, rfl, rfl⟩
  unfold hostFeed; rw [dif_pos hs]
  obtain ⟨hp, ht⟩ := Classical.choose_spec hs
  rw [hinj _ _ hp ht]

end Exec

end DG
end DSP

namespace DSP
namespace DG
open Classical

/-! ## The FIR systolic arrays compute the FIR filter (§7.3) -/

theorem dot_sub (a b c : Idx) : dot a (add b (smul (-1) c)) = dot a b - dot a c := by
  simp only [dot, add, smul]; grind

/-- Edge orientations of the FIR DG used by the book's designs: the input edge [0 1]ᵀ and the result edge
    [1 −1]ᵀ may be reversed (p. 198); both at once would make the DG cyclic. -/
structure Orient where
  rx : Bool
  ry : Bool
deriving DecidableEq, Repr

def Orient.edge (o : Orient) : Fin 3 → Idx
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => if o.rx then (0, -1) else (0, 1)
  | ⟨_ + 2, _⟩ => if o.ry then (-1, 1) else (1, -1)

def Orient.edges (o : Orient) : List Idx := [o.edge 0, o.edge 1, o.edge 2]

@[simp] theorem Orient.edge0 (o : Orient) : o.edge 0 = (1, 0) := rfl
@[simp] theorem Orient.edge1 (o : Orient) : o.edge 1 = if o.rx then (0, -1) else (0, 1) := rfl
@[simp] theorem Orient.edge2 (o : Orient) : o.edge 2 = if o.ry then (-1, 1) else (1, -1) := rfl

def Orient.Valid (o : Orient) : Prop := ¬ (o.rx = true ∧ o.ry = true)
instance (o : Orient) : Decidable o.Valid := by unfold Orient.Valid; exact inferInstance

def orients : List Orient := [⟨false, false⟩, ⟨true, false⟩, ⟨false, true⟩]

/-- Every design of §7.3 and Example 7.4.1 uses the FIR edges with one of the three acyclic orientations. -/
theorem designs_orient : ∀ D ∈ designs, ∃ o ∈ orients, o.edges = D.edges := by decide

/-- Coefficient w_j and the input window x(i) (zero outside 0 ≤ i < K). -/
def wAt (b : List Int) (j : Int) : Int := coeffs b j.toNat
def xK (x : Signal Int) (K : Nat) (i : Int) : Int := if 0 ≤ i ∧ i < K then x i.toNat else 0

/-- The partial result carried by node (i, j) of the FIR DG: Σ over the taps already visited by y(i + j). -/
def yAt (o : Orient) (b : List Int) (x : Signal Int) (K : Nat) (i j : Int) : Int :=
  if o.ry then sumTo (j.toNat + 1) (fun r => coeffs b (j.toNat - r) * xK x K (i + r))
  else sumTo (b.length - j.toNat) (fun r => coeffs b (j.toNat + r) * xK x K (i - r))

/-- Node values (weight, input, partial result). -/
def firNode (o : Orient) (b : List Int) (x : Signal Int) (K : Nat) (I : Idx) : Int × Int × Int :=
  (wAt b I.2, xK x K I.1, yAt o b x K I.1 I.2)

/-- The FIR DG of N = |b| taps over K samples, mapped by m: weight, input and result edges in orientation o. -/
def firExec (m : Mapping) (o : Orient) (b : List Int) (K : Nat) : Exec Idx Int (Int × Int × Int) 3 where
  mem I := -((b.length : Int) - 1) ≤ I.1 ∧ I.1 < K ∧ 0 ≤ I.2 ∧ I.2 < b.length
  proc := m.proc
  time := m.time
  pred k I := add I (smul (-1) (o.edge k))
  src k q := q - dot m.p (o.edge k)
  lat k := dot m.s (o.edge k)
  f _ v := ((v 0).1, (v 1).2.1, (v 2).2.2 + (v 0).1 * (v 1).2.1)

/-- Boundary values: w_j enters the weight edge, x(i) the input edge, 0 the result edge. -/
def firBnd (b : List Int) (x : Signal Int) (K : Nat) : Fin 3 → Idx → Int × Int × Int :=
  fun k I => if k = 0 then (wAt b I.2, 0, 0) else if k = 1 then (0, xK x K I.1, 0) else (0, 0, 0)

theorem firExec_uniform (m : Mapping) (o : Orient) (b : List Int) (K : Nat) : (firExec m o b K).Uniform := by
  intro k I
  simp only [firExec, Mapping.proc, Mapping.time]
  exact ⟨dot_sub _ _ _, dot_sub _ _ _⟩

theorem firExec_injective (m : Mapping) (hf : m.Feasible) (o : Orient) (b : List Int) (K : Nat) :
    (firExec m o b K).Injective :=
  fun I J hp ht => Mapping.injective m hf I J hp ht

/-- A ranking for each acyclic orientation (c·e ≥ 1 on all three edges). -/
def Orient.rank (o : Orient) (b : List Int) (K : Nat) (I : Idx) : Nat :=
  let c : Int × Int := if o.rx then (2, -1) else if o.ry then (1, 2) else (3, 1)
  (c.1 * I.1 + c.2 * I.2 + 4 * ((b.length : Int) + K)).toNat

theorem firExec_ranked (m : Mapping) (o : Orient) (ho : o.Valid) (b : List Int) (K : Nat) :
    (firExec m o b K).Ranked (o.rank b K) := by
  intro k I hI hP
  obtain ⟨rx, ry⟩ := o
  obtain ⟨i, j⟩ := I
  simp only [Orient.Valid] at ho
  simp only [firExec, add, smul] at hI hP ⊢
  simp only [Orient.rank]
  match k with
  | ⟨0, _⟩ => cases rx <;> cases ry <;> simp_all [Orient.edge] <;> omega
  | ⟨1, _⟩ => cases rx <;> cases ry <;> simp_all [Orient.edge] <;> omega
  | ⟨2, _⟩ => cases rx <;> cases ry <;> simp_all [Orient.edge] <;> omega

/-- Peel the first tap off the forward accumulation. -/
theorem yFwd_split (b : List Int) (x : Signal Int) (K : Nat) (i : Int) (jn : Nat) (h : jn < b.length) :
    sumTo (b.length - jn) (fun r => coeffs b (jn + r) * xK x K (i - r)) =
      coeffs b jn * xK x K i + sumTo (b.length - (jn + 1)) (fun r => coeffs b (jn + 1 + r) * xK x K (i - 1 - r)) := by
  rw [show b.length - jn = (b.length - (jn + 1)) + 1 by omega, sumTo_succ_front]
  simp only [Nat.add_zero, Int.natCast_zero, Int.sub_zero]
  congr 1; apply sumTo_congr; intro r _
  rw [show jn + (r + 1) = jn + 1 + r by omega, show i - ((r + 1 : Nat) : Int) = i - 1 - r by omega]

/-- Peel the first tap off the reversed accumulation. -/
theorem yRev_split (b : List Int) (x : Signal Int) (K : Nat) (i : Int) (jn : Nat) :
    sumTo (jn + 1 + 1) (fun r => coeffs b (jn + 1 - r) * xK x K (i + r)) =
      coeffs b (jn + 1) * xK x K i + sumTo (jn + 1) (fun r => coeffs b (jn - r) * xK x K (i + 1 + r)) := by
  rw [sumTo_succ_front]
  simp only [Nat.sub_zero, Int.natCast_zero, Int.add_zero]
  congr 1; apply sumTo_congr; intro r _
  rw [show jn + 1 - (r + 1) = jn - r by omega, show i + ((r + 1 : Nat) : Int) = i + 1 + r by omega]

theorem sumTo_zero_of (L : Nat) (f : Nat → Int) (h : ∀ r, r < L → f r = 0) : sumTo L f = 0 := sumTo_eq_zero L f h

theorem xK_neg (x : Signal Int) (K : Nat) (i : Int) (h : i < 0 ∨ K ≤ i) : xK x K i = 0 := by
  simp only [xK]; split <;> omega

/-- One step of the forward accumulation (result edge [1 −1]ᵀ): y(i, j) = y(i − 1, j + 1) + w_j·x(i), the
    predecessor's term being 0 when it lies outside the DG. -/
theorem yFwd_step (rx : Bool) (b : List Int) (x : Signal Int) (K : Nat) (i j : Int)
    (h1 : -((b.length : Int) - 1) ≤ i) (h2 : i < K) (h3 : 0 ≤ j) (h4 : j < b.length) :
    yAt ⟨rx, false⟩ b x K i j =
      (if -((b.length : Int) - 1) ≤ i - 1 ∧ i - 1 < K ∧ 0 ≤ j + 1 ∧ j + 1 < b.length
        then yAt ⟨rx, false⟩ b x K (i - 1) (j + 1) else 0) + wAt b j * xK x K i := by
  simp only [yAt, Bool.false_eq_true, if_false, wAt]
  rw [yFwd_split b x K i j.toNat (by omega), Int.add_comm]
  congr 1
  split
  · rw [show (j + 1).toNat = j.toNat + 1 by omega]
  next hc =>
    by_cases hj : j + 1 < b.length
    · apply sumTo_zero_of; intro r _
      rw [xK_neg x K _ (Or.inl (by omega)), Int.mul_zero]
    · rw [show b.length - (j.toNat + 1) = 0 by omega]; rfl

/-- One step of the reversed accumulation (result edge [−1 1]ᵀ): y(i, j) = y(i + 1, j − 1) + w_j·x(i). -/
theorem yRev_step (rx : Bool) (b : List Int) (x : Signal Int) (K : Nat) (i j : Int)
    (h1 : -((b.length : Int) - 1) ≤ i) (h2 : i < K) (h3 : 0 ≤ j) (h4 : j < b.length) :
    yAt ⟨rx, true⟩ b x K i j =
      (if -((b.length : Int) - 1) ≤ i + 1 ∧ i + 1 < K ∧ 1 ≤ j ∧ j - 1 < b.length
        then yAt ⟨rx, true⟩ b x K (i + 1) (j - 1) else 0) + wAt b j * xK x K i := by
  simp only [yAt, if_true, wAt]
  by_cases hj : 1 ≤ j
  · obtain ⟨jp, hjp⟩ : ∃ jp : Nat, j.toNat = jp + 1 := ⟨j.toNat - 1, by omega⟩
    rw [hjp, yRev_split, Int.add_comm, show (j - 1).toNat = jp by omega]
    congr 1
    split
    · rfl
    next hc =>
      apply sumTo_zero_of; intro r _
      rw [xK_neg x K _ (Or.inr (by omega)), Int.mul_zero]
  · rw [if_neg (by omega), show j.toNat = 0 by omega]
    simp [sumTo]

/-- The closed-form node values solve the FIR DG for every acyclic orientation. -/
theorem firNode_solves (m : Mapping) (o : Orient) (ho : o.Valid) (b : List Int) (x : Signal Int) (K : Nat) :
    (firExec m o b K).Solves (firNode o b x K) (firBnd b x K) := by
  intro I hI
  obtain ⟨i, j⟩ := I
  have hmem : ∀ J : Idx, (firExec m o b K).mem J =
      (-((b.length : Int) - 1) ≤ J.1 ∧ J.1 < K ∧ 0 ≤ J.2 ∧ J.2 < b.length) := fun _ => rfl
  have hp : ∀ k, (firExec m o b K).pred k (i, j) = (i - (o.edge k).1, j - (o.edge k).2) := by
    intro k; simp only [firExec, add, smul]; congr 1 <;> omega
  have hf : (firExec m o b K).f = fun _ v => ((v 0).1, (v 1).2.1, (v 2).2.2 + (v 0).1 * (v 1).2.1) := rfl
  rw [hmem] at hI
  obtain ⟨h1, h2, h3, h4⟩ := hI
  simp only at h1 h2 h3 h4
  rw [hf]; simp only [hp, hmem]
  obtain ⟨rx, ry⟩ := o
  simp only [Orient.Valid] at ho
  simp only [Orient.edge0, Orient.edge1, Orient.edge2, firBnd, firNode]
  cases rx <;> cases ry <;> simp at ho ⊢ <;> refine ⟨by split <;> rfl, by split <;> rfl, ?_⟩
  · rw [yFwd_step _ b x K i j h1 h2 h3 h4]
    congr 1
    · split <;> rfl
    · congr 1 <;> split <;> rfl
  · rw [yRev_step _ b x K i j h1 h2 h3 h4]
    congr 1
    · split <;> rfl
    · congr 1 <;> split <;> rfl
  · rw [yFwd_step _ b x K i j h1 h2 h3 h4]
    congr 1
    · split <;> rfl
    · congr 1 <;> split <;> rfl

theorem xK_delay (x : Signal Int) (K n r : Nat) (hn : n < K) : xK x K ((n : Int) - r) = delay r x n := by
  simp only [xK, delay]
  by_cases h : r ≤ n
  · rw [if_pos (by omega), if_pos h]; congr 1; omega
  · rw [if_neg (by omega), if_neg h]

/-- The node whose result edge leaves the DG carrying y(n): (n, 0), or (n − N + 1, N − 1) when the result edge is
    reversed. -/
def outNode (o : Orient) (b : List Int) (n : Nat) : Idx :=
  if o.ry then ((n : Int) - ((b.length : Int) - 1), (b.length : Int) - 1) else ((n : Int), 0)

/-- **Every feasible FIR systolic array computes the FIR filter**, clock by clock: for any design (d, p, s) with
    pᵀd = 0, sᵀd ≠ 0 and the FIR edges in any acyclic orientation, any number of taps N ≥ 1, any input and any
    run of the array whose host feeds the weights, the inputs and 0 into the boundary links, the result leaving
    the output node at processor pᵀO and clock sᵀO is y(n) = Σ_j w_j x(n − j), for every n < K. -/
theorem firArray_correct (m : Mapping) (hf : m.Feasible) (o : Orient) (ho : o.Valid) (b : List Int)
    (hN : 0 < b.length) (x : Signal Int) (K : Nat) (arr : Int → Int → Int × Int × Int)
    (feed : Fin 3 → Int → Int → Int × Int × Int) (hfeed : (firExec m o b K).Feeds feed (firBnd b x K))
    (hrun : (firExec m o b K).Run arr feed) (n : Nat) (hn : n < K) :
    (arr (m.proc (outNode o b n)) (m.time (outNode o b n))).2.2 = firSpec b x n := by
  have hc := (firExec m o b K).run_correct (firExec_injective m hf o b K) (firExec_uniform m o b K)
    (o.rank b K) (firExec_ranked m o ho b K) arr feed (firBnd b x K) hfeed hrun (firNode o b x K)
    (firNode_solves m o ho b x K) (outNode o b n) (by
      simp only [firExec, outNode]; split <;> simp <;> omega)
  have hp : (firExec m o b K).proc = m.proc := rfl
  have ht : (firExec m o b K).time = m.time := rfl
  rw [hp, ht] at hc
  rw [hc]
  obtain ⟨rx, ry⟩ := o
  simp only [firNode, outNode, yAt, firSpec]
  cases ry
  · simp only [Bool.false_eq_true, if_false, Int.toNat_zero, Nat.sub_zero, Nat.zero_add]
    apply sumTo_congr; intro r _
    rw [show ((n : Int), (0 : Int)).1 - r = (n : Int) - r from rfl, xK_delay x K n r hn]
  · simp only [if_true]
    rw [show ((b.length : Int) - 1).toNat = b.length - 1 by omega, show b.length - 1 + 1 = b.length by omega,
      ← sumTo_reverse b.length (fun k => coeffs b k * delay k x n)]
    apply sumTo_congr; intro r hr
    rw [← xK_delay x K n _ hn]; congr 2; omega

/-- **All ten FIR systolic designs of §7.3 and Example 7.4.1 compute the FIR filter** at clock level: B1, B2, F, R1,
    R2, dual R2, W1, W2, dual W2 and the design of Fig. 7.16. -/
theorem designs_compute_fir : ∀ D ∈ designs, ∃ o : Orient, o.Valid ∧ o.edges = D.edges ∧
    ∀ (b : List Int), 0 < b.length → ∀ (x : Signal Int) (K : Nat) (arr : Int → Int → Int × Int × Int)
      (feed : Fin 3 → Int → Int → Int × Int × Int), (firExec D.m o b K).Feeds feed (firBnd b x K) →
      (firExec D.m o b K).Run arr feed → ∀ n < K,
      (arr (D.m.proc (outNode o b n)) (D.m.time (outNode o b n))).2.2 = firSpec b x n := by
  intro D hD
  obtain ⟨o, ho, he⟩ := designs_orient D hD
  have hval : o.Valid := by
    simp only [orients, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  refine ⟨o, hval, he, fun b hN x K arr feed hfeed hrun n hn => ?_⟩
  exact firArray_correct D.m ((designs_feasible D hD).1) o hval b hN x K arr feed hfeed hrun n hn

/-- Such a run exists for every design: the host feed of `Exec.hostFeed` and the run of `Exec.canonical`. -/
theorem firArray_run_exists (m : Mapping) (hf : m.Feasible) (o : Orient) (ho : o.Valid) (b : List Int)
    (x : Signal Int) (K : Nat) :
    ∃ arr feed, (firExec m o b K).Feeds feed (firBnd b x K) ∧ (firExec m o b K).Run arr feed :=
  ⟨_, _, (firExec m o b K).hostFeed_feeds (firExec_injective m hf o b K) (firBnd b x K) (0, 0, 0),
    (firExec m o b K).run_exists (firExec_injective m hf o b K) (firExec_uniform m o b K) _ _
      ((firExec m o b K).hostFeed_feeds (firExec_injective m hf o b K) (firBnd b x K) (0, 0, 0))
      (firNode o b x K) (firNode_solves m o ho b x K) (0, 0, 0)⟩

end DG
end DSP

namespace DSP
namespace DG

/-! ## Matrix-matrix multiplication and 2D systolic arrays (§7.5) -/

/-- A node index (i, j, k) of a 3D DG, also a 3D vector. -/
abbrev Idx3 := Int × Int × Int

def dot3 (a b : Idx3) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def sub3 (a b : Idx3) : Idx3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def cross (a b : Idx3) : Idx3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

theorem dot3_sub (a b c : Idx3) : dot3 a (sub3 b c) = dot3 a b - dot3 a c := by
  simp only [dot3, sub3]; grind

/-- Cramer's rule for M = [P₁; P₂; s]: det M · u = (P₂×s)(P₁·u) + (s×P₁)(P₂·u) + (P₁×P₂)(s·u). -/
theorem cramer (P1 P2 s u : Idx3) :
    dot3 s (cross P1 P2) * u.1 = (cross P2 s).1 * dot3 P1 u + (cross s P1).1 * dot3 P2 u + (cross P1 P2).1 * dot3 s u ∧
    dot3 s (cross P1 P2) * u.2.1 = (cross P2 s).2.1 * dot3 P1 u + (cross s P1).2.1 * dot3 P2 u + (cross P1 P2).2.1 * dot3 s u ∧
    dot3 s (cross P1 P2) * u.2.2 = (cross P2 s).2.2 * dot3 P1 u + (cross s P1).2.2 * dot3 P2 u + (cross P1 P2).2.2 * dot3 s u := by
  obtain ⟨a, b, c⟩ := P1; obtain ⟨d, e, f⟩ := P2; obtain ⟨g, h, i⟩ := s; obtain ⟨x, y, z⟩ := u
  simp only [dot3, cross]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A linear mapping of a 3D DG onto a 2D array: projection d, processor space matrix Pᵀ (rows P₁, P₂), schedule s. -/
structure Mapping3 where
  d : Idx3
  P1 : Idx3
  P2 : Idx3
  s : Idx3
deriving DecidableEq, Repr

namespace Mapping3
variable (m : Mapping3)

/-- Feasible: Pᵀd = 0, sᵀd ≠ 0 and Pᵀ has rank 2 (P₁ × P₂ ≠ 0). -/
def Feasible : Prop := dot3 m.P1 m.d = 0 ∧ dot3 m.P2 m.d = 0 ∧ dot3 m.s m.d ≠ 0 ∧ cross m.P1 m.P2 ≠ (0, 0, 0)
instance : Decidable m.Feasible := by unfold Feasible; exact inferInstance

def proc (I : Idx3) : Int × Int := (dot3 m.P1 I, dot3 m.P2 I)
def time (I : Idx3) : Int := dot3 m.s I
def edgeMap (e : Idx3) : (Int × Int) × Int := ((dot3 m.P1 e, dot3 m.P2 e), dot3 m.s e)
def hueDen : Nat := (dot3 m.s m.d).natAbs

/-- Feasibility makes [Pᵀ; sᵀ] nonsingular: det · d = (sᵀd)(P₁×P₂), so det = 0 would force P₁×P₂ = 0. -/
theorem det_ne_zero (hf : m.Feasible) : dot3 m.s (cross m.P1 m.P2) ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  intro h0
  obtain ⟨c1, c2, c3⟩ := cramer m.P1 m.P2 m.s m.d
  rw [h0, h1, h2, Int.zero_mul] at c1 c2 c3
  simp only [Int.mul_zero, Int.zero_add] at c1 c2 c3
  apply h4
  have e1 := (Int.mul_eq_zero.mp c1.symm).resolve_right h3
  have e2 := (Int.mul_eq_zero.mp c2.symm).resolve_right h3
  have e3 := (Int.mul_eq_zero.mp c3.symm).resolve_right h3
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- A feasible 3D mapping puts no two computations on one processor at one clock. -/
theorem injective (hf : m.Feasible) (I J : Idx3) (hp : m.proc I = m.proc J) (ht : m.time I = m.time J) : I = J := by
  have hdet := m.det_ne_zero hf
  simp only [proc, time, Prod.mk.injEq] at hp ht
  obtain ⟨c1, c2, c3⟩ := cramer m.P1 m.P2 m.s (sub3 I J)
  rw [dot3_sub, dot3_sub, dot3_sub, hp.1, hp.2, ht] at c1 c2 c3
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero] at c1 c2 c3
  have e1 := (Int.mul_eq_zero.mp c1).resolve_left hdet
  have e2 := (Int.mul_eq_zero.mp c2).resolve_left hdet
  have e3 := (Int.mul_eq_zero.mp c3).resolve_left hdet
  obtain ⟨i1, i2, i3⟩ := I; obtain ⟨j1, j2, j3⟩ := J
  simp only [sub3] at e1 e2 e3
  simp only [Prod.mk.injEq]; omega

end Mapping3

/-- RIA of the matrix product (p. 206): a(i, j, k) = a(i, j − 1, k), b(i, j, k) = b(i − 1, j, k),
    c(i, j, k) = c(i, j, k − 1) + a(i, j, k)·b(i, j, k). Fundamental edges a [0 1 0]ᵀ, b [1 0 0]ᵀ, c [0 0 1]ᵀ. -/
def matEdge : Fin 3 → Idx3
  | ⟨0, _⟩ => (0, 1, 0)
  | ⟨1, _⟩ => (1, 0, 0)
  | ⟨_ + 2, _⟩ => (0, 0, 1)

/-- The matrix-product DG (R × C result, inner dimension Kk) mapped by m. Node value (a, b, c). -/
def matExec (m : Mapping3) (R C Kk : Nat) : Exec Idx3 (Int × Int) (Int × Int × Int) 3 where
  mem I := 0 ≤ I.1 ∧ I.1 < R ∧ 0 ≤ I.2.1 ∧ I.2.1 < C ∧ 0 ≤ I.2.2 ∧ I.2.2 < Kk
  proc := m.proc
  time := m.time
  pred k I := sub3 I (matEdge k)
  src k q := (q.1 - dot3 m.P1 (matEdge k), q.2 - dot3 m.P2 (matEdge k))
  lat k := dot3 m.s (matEdge k)
  f _ v := ((v 0).1, (v 1).2.1, (v 2).2.2 + (v 0).1 * (v 1).2.1)

/-- Partial sum Σ_{t ≤ k} A(i, t)·B(t, j). -/
def matAcc (A B : Nat → Nat → Int) (i j k : Int) : Int :=
  sumTo (k.toNat + 1) (fun t => A i.toNat t * B t j.toNat)

def matNode (A B : Nat → Nat → Int) (I : Idx3) : Int × Int × Int :=
  (A I.1.toNat I.2.2.toNat, B I.2.2.toNat I.2.1.toNat, matAcc A B I.1 I.2.1 I.2.2)

/-- Boundary: a(i, k) enters the a-edge at j = 0, b(k, j) the b-edge at i = 0, c starts at 0. -/
def matBnd (A B : Nat → Nat → Int) : Fin 3 → Idx3 → Int × Int × Int :=
  fun k I => if k = 0 then (A I.1.toNat I.2.2.toNat, 0, 0)
    else if k = 1 then (0, B I.2.2.toNat I.2.1.toNat, 0) else (0, 0, 0)

theorem matExec_uniform (m : Mapping3) (R C Kk : Nat) : (matExec m R C Kk).Uniform := by
  intro k I
  constructor <;> simp [matExec, Mapping3.proc, Mapping3.time, dot3_sub]

theorem matExec_ranked (m : Mapping3) (R C Kk : Nat) :
    (matExec m R C Kk).Ranked (fun I => (I.1 + I.2.1 + I.2.2 + 1).toNat) := by
  intro k I hI _
  obtain ⟨i, j, l⟩ := I
  simp only [matExec] at hI ⊢
  match k with
  | ⟨0, _⟩ => simp only [matEdge, sub3]; omega
  | ⟨1, _⟩ => simp only [matEdge, sub3]; omega
  | ⟨2, _⟩ => simp only [matEdge, sub3]; omega

theorem matNode_solves (m : Mapping3) (R C Kk : Nat) (A B : Nat → Nat → Int) :
    (matExec m R C Kk).Solves (matNode A B) (matBnd A B) := by
  intro I hI
  obtain ⟨i, j, l⟩ := I
  have hmem : ∀ J : Idx3, (matExec m R C Kk).mem J =
      (0 ≤ J.1 ∧ J.1 < R ∧ 0 ≤ J.2.1 ∧ J.2.1 < C ∧ 0 ≤ J.2.2 ∧ J.2.2 < Kk) := fun _ => rfl
  have hf : (matExec m R C Kk).f = fun _ v => ((v 0).1, (v 1).2.1, (v 2).2.2 + (v 0).1 * (v 1).2.1) := rfl
  have hp : ∀ k, (matExec m R C Kk).pred k (i, j, l) = sub3 (i, j, l) (matEdge k) := fun _ => rfl
  rw [hmem] at hI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  simp only at h1 h2 h3 h4 h5 h6
  rw [hf]; simp only [hp, hmem]
  have e0 : matEdge 0 = (0, 1, 0) := rfl
  have e1 : matEdge 1 = (1, 0, 0) := rfl
  have e2 : matEdge 2 = (0, 0, 1) := rfl
  simp only [e0, e1, e2, sub3, matBnd, matNode, Int.sub_zero, Prod.mk.injEq]
  refine ⟨by split <;> rfl, by split <;> rfl, ?_⟩
  have hacc : ∀ c : Prop, [Decidable c] → (c → (l - 1).toNat + 1 = l.toNat) → (¬ c → l = 0) →
      matAcc A B i j l = (if c then matAcc A B i j (l - 1) else 0) + A i.toNat l.toNat * B l.toNat j.toNat := by
    intro c _ hc hn
    simp only [matAcc]
    by_cases h : c
    · rw [if_pos h, ← hc h, sumTo_succ, hc h]
    · rw [if_neg h, hn h]; simp [sumTo]
  rw [hacc (0 ≤ i ∧ i < R ∧ 0 ≤ j ∧ j < C ∧ 0 ≤ l - 1 ∧ l - 1 < Kk) (fun _ => by omega) (fun h => by omega)]
  congr 1
  · split <;> rfl
  · congr 1 <;> split <;> rfl

/-- **Every feasible projection of the matrix-product DG is a 2D systolic array that computes C = AB**: in any
    clock-level run whose host feeds a(i, k), b(k, j) and 0 at the boundary, the c-value leaving node
    (i, j, Kk − 1) at processor Pᵀ(i, j, Kk − 1) and clock sᵀ(i, j, Kk − 1) is Σₜ A(i, t)·B(t, j). -/
theorem matArray_correct (m : Mapping3) (hf : m.Feasible) (R C Kk : Nat) (hK : 0 < Kk) (A B : Nat → Nat → Int)
    (arr : Int × Int → Int → Int × Int × Int) (feed : Fin 3 → Int × Int → Int → Int × Int × Int)
    (hfeed : (matExec m R C Kk).Feeds feed (matBnd A B)) (hrun : (matExec m R C Kk).Run arr feed)
    (i j : Nat) (hi : i < R) (hj : j < C) :
    (arr (m.proc (i, j, Kk - 1)) (m.time (i, j, Kk - 1))).2.2 = sumTo Kk (fun t => A i t * B t j) := by
  have hc := (matExec m R C Kk).run_correct (fun I J hp ht => m.injective hf I J hp ht)
    (matExec_uniform m R C Kk) _ (matExec_ranked m R C Kk) arr feed (matBnd A B) hfeed hrun (matNode A B)
    (matNode_solves m R C Kk A B) ((i : Int), (j : Int), ((Kk : Int) - 1))
    (by simp only [matExec]; omega)
  have hp : (matExec m R C Kk).proc = m.proc := rfl
  have ht : (matExec m R C Kk).time = m.time := rfl
  rw [hp, ht] at hc
  rw [hc]
  simp only [matNode, matAcc, Int.toNat_natCast]
  rw [show ((Kk : Int) - 1).toNat + 1 = Kk by omega]

/-! ### The book's 2D arrays (Solutions 1–7, p. 207–210) -/

/-- Solution 1: Kung's array, Fig. 7.19 (d = [0 0 1]ᵀ). -/
def sol1 : Mapping3 := ⟨(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 1)⟩
/-- Solution 2 with the second row of Pᵀ corrected to (0 1 1) (Weiser–Davis, Fig. 7.20); see `sol2_printed_bad`. -/
def sol2 : Mapping3 := ⟨(1, 1, -1), (1, 0, 1), (0, 1, 1), (1, 1, 1)⟩
/-- Solution 3 (Schreiber–Rao). -/
def sol3 : Mapping3 := ⟨(1, 0, 1), (1, 0, -1), (0, 1, 0), (1, 1, 1)⟩
/-- Solution 4 (Kung–Leiserson). -/
def sol4 : Mapping3 := ⟨(1, 1, 1), (1, 0, -1), (0, 1, -1), (1, 1, 1)⟩
def sol5 : Mapping3 := ⟨(0, 1, -1), (0, 1, 1), (1, 0, 0), (1, 2, 1)⟩
def sol6 : Mapping3 := ⟨(2, 1, 1), (1, -1, -1), (0, 1, -1), (1, 1, 1)⟩

/-- Solution 2 as printed (p. 208): Pᵀ = [1 0 1; 1 1 1], for which Pᵀd = (0, 1)ᵀ, not 0 as the book states. -/
def sol2Printed : Mapping3 := ⟨(1, 1, -1), (1, 0, 1), (1, 1, 1), (1, 1, 1)⟩
/-- Solution 7 as printed (p. 210): d = [−1 −1 2]ᵀ, Pᵀ = [1 1 0; 1 −1 0]; Pᵀd = (−2, 0)ᵀ. -/
def sol7Printed : Mapping3 := ⟨(-1, -1, 2), (1, 1, 0), (1, -1, 0), (1, 2, 1)⟩

def matSols : List Mapping3 := [sol1, sol2, sol3, sol4, sol5, sol6]

theorem matSols_feasible : ∀ m ∈ matSols, m.Feasible := by decide

/-- HUE denominators |sᵀd|: 1, 1, 2, 3, 1, 4. -/
theorem matSols_hue : matSols.map Mapping3.hueDen = [1, 1, 2, 3, 1, 4] := by decide

/-- Table 7.9 (edge mapping (Pᵀe, sᵀe) for a, b, c), Solutions 1 and 2. -/
theorem table79 :
    [(0, 1, 0), (1, 0, 0), (0, 0, 1)].map sol1.edgeMap = [((0, 1), 1), ((1, 0), 1), ((0, 0), 1)] ∧
    [(0, 1, 0), (1, 0, 0), (0, 0, 1)].map sol2.edgeMap = [((0, 1), 1), ((1, 0), 1), ((1, 1), 1)] := by decide

/-- Erratum: the printed Solution 2 is infeasible (Pᵀd = (0, 1)ᵀ) and disagrees with Table 7.9 on the b edge. -/
theorem sol2_printed_bad : ¬ sol2Printed.Feasible ∧ dot3 sol2Printed.P2 sol2Printed.d = 1 ∧
    sol2Printed.edgeMap (1, 0, 0) = ((1, 1), 1) := by decide

/-- Erratum: the printed Solution 7 is infeasible (Pᵀd = (−2, 0)ᵀ). -/
theorem sol7_printed_bad : ¬ sol7Printed.Feasible ∧ dot3 sol7Printed.P1 sol7Printed.d = -2 := by decide

/-- Every listed solution yields a 2D array computing C = AB. -/
theorem matSols_compute : ∀ m ∈ matSols, ∀ (R C Kk : Nat), 0 < Kk → ∀ (A B : Nat → Nat → Int)
    (arr : Int × Int → Int → Int × Int × Int) (feed : Fin 3 → Int × Int → Int → Int × Int × Int),
    (matExec m R C Kk).Feeds feed (matBnd A B) → (matExec m R C Kk).Run arr feed → ∀ i < R, ∀ j < C,
    (arr (m.proc (i, j, Kk - 1)) (m.time (i, j, Kk - 1))).2.2 = sumTo Kk (fun t => A i t * B t j) :=
  fun m hm R C Kk hK A B arr feed hfeed hrun i hi j hj =>
    matArray_correct m (matSols_feasible m hm) R C Kk hK A B arr feed hfeed hrun i j hi hj

/-! ## Systolic design for DGs containing delays (§7.6) -/

/-- Iteration l of node I runs at sᵀI + l·N′·|sᵀd| (p. 211): the iteration period is N′|sᵀd|. -/
def iterTime (s d I : Idx) (N' : Nat) (l : Int) : Int := dot s I + l * (N' * (dot s d).natAbs)

/-- **Scheduling inequality (7.24).** An edge e = I_y − I_x carrying w delays (iteration l of x feeds iteration
    l + w of y) is respected in every iteration iff sᵀe + w·N′·|sᵀd| ≥ T_x. -/
theorem delaySched_iff (s d Ix e : Idx) (w N' T : Nat) :
    (∀ l : Int, iterTime s d Ix N' l + T ≤ iterTime s d (add Ix e) N' (l + w)) ↔
      (T : Int) ≤ dot s e + w * (N' * (dot s d).natAbs) := by
  simp only [iterTime, dot_add, Int.add_mul]
  constructor
  · intro h; have := h 0; omega
  · intro h l; omega

/-- Link delay of an edge with w delays (Table 7.10): sᵀe + w·N′·|sᵀd|. -/
def delayLink (s d e : Idx) (w N' : Nat) : Int := dot s e + w * (N' * (dot s d).natAbs)

/-- Example 7.6.1: edges a = [0 1]ᵀ, b = [1 0]ᵀ, c = [−1 −1]ᵀ with 4 delays; d = [0 1]ᵀ, N′ = 4, T = 1. With
    sᵀd = s₂ > 0 the three inequalities are s₂ ≥ 1, s₁ ≥ 1 and 15s₂ − s₁ ≥ 1. -/
theorem ex761_ineq (s : Idx) (hs : 0 < s.2) :
    ((1 : Int) ≤ delayLink s (0, 1) (0, 1) 0 4 ∧ (1 : Int) ≤ delayLink s (0, 1) (1, 0) 0 4 ∧
      (1 : Int) ≤ delayLink s (0, 1) (-1, -1) 4 4) ↔ (1 ≤ s.2 ∧ 1 ≤ s.1 ∧ 1 ≤ 15 * s.2 - s.1) := by
  obtain ⟨s1, s2⟩ := s
  simp only [delayLink, dot] at hs ⊢
  have : ((s1 * 0 + s2 * 1).natAbs : Int) = s2 := by omega
  rw [this]; omega

/-- s = (1, 1), p = (1, 0): feasible (pᵀd = 0, sᵀd = 1, HUE = 1) and Table 7.10. -/
theorem table710 : dot (1, 0) (0, 1) = 0 ∧ dot (1, 1) (0, 1) = 1 ∧
    [((0 : Int), (1 : Int)), (1, 0), (-1, -1)].map (fun e => dot (1, 0) e) = [0, 1, -1] ∧
    [delayLink (1, 1) (0, 1) (0, 1) 0 4, delayLink (1, 1) (0, 1) (1, 0) 0 4, delayLink (1, 1) (0, 1) (-1, -1) 4 4] =
      [1, 1, 14] := by decide

end DG
end DSP
