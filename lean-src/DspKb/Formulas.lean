/-
  Part 17: general metric formulas for the transformation catalogue, in the input graph's parameters.

  * Operator (node) split on ANY DFG (`GDFG.split`): node v with f_v = f₂ ∘ f₁ becomes v (f₁) → N (f₂);
    every behaviour carries over (`split_sol`); edges +1, nodes +1, delays unchanged (`split_ins_*`).
  * Unfolding totals over V nodes: edges(G_J) = J·edges(G) (`unfold_edgeCount`), delays(G_J) = delays(G)
    (`unfold_delayCount`, the book's Property 5.3.1 for the whole graph).
  * L-parallel M-tap FIR: total block delays Σ_j Σ_i ⌈(j − i)/L⌉ = M(M − 1)/2, for every L (`blockFIR_totalDelays`).
-/
import DspKb.Block

set_option linter.unusedSectionVars false

namespace DSP

theorem sumTo_append (a b : Nat) (f : Nat → Int) : sumTo (a + b) f = sumTo a f + sumTo b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumTo_zero]
  | succ b ih => rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ, Int.add_assoc]

theorem sumTo_block (V J : Nat) (f : Nat → Int) :
    sumTo (V * J) f = sumTo V (fun v => sumTo J (fun q => f (v * J + q))) := by
  induction V with
  | zero => simp [sumTo_zero]
  | succ V ih => rw [Nat.succ_mul, sumTo_append, ih, sumTo_succ]

theorem sumTo_const (n : Nat) (c : Int) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumTo_zero]
  | succ n ih => rw [sumTo_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumTo_list_swap {β : Type} (n : Nat) (l : List β) (g : Nat → β → Int) :
    sumTo n (fun q => (l.map (g q)).sum) = (l.map (fun e => sumTo n (fun q => g q e))).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; rw [sumTo_const]; simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons]; rw [sumTo_add, ih]

/-! ### Node split on a general DFG -/

namespace GDFG
variable {α : Type} [Zero α]

/-- Edges that left `v` now leave the new node `N`. -/
def redirect (v N : Nat) (e : Nat × Nat) : Nat × Nat := if e.1 = v then (N, e.2) else e

/-- Split node `v` into `v` (computing f₁) and a new node `N` (computing f₂) joined by a 0-delay edge. -/
def split (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (f₂ : α → α) : GDFG α where
  ins u := if u = N then [(v, 0)] else (G.ins u).map (redirect v N)
  fn u := if u = N then (fun _ l => f₂ (l.headD 0)) else if u = v then f₁ else G.fn u

/-- The node signals after the split. -/
def splitSig (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (x : Signal α) (s : Nat → Signal α) :
    Nat → Signal α :=
  fun u => if u = N then s v else if u = v then (fun n => f₁ (x n) ((G.ins v).map (fun e => delay e.2 (s e.1) n))) else s u

/-- **Node split preserves the behaviour of any DFG** (loops, nonlinear nodes), when f_v = f₂ ∘ f₁ and N is new. -/
theorem split_sol (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (f₂ : α → α)
    (hf : ∀ a l, G.fn v a l = f₂ (f₁ a l)) (hN : N ≠ v) (hfresh : ∀ u, ∀ e ∈ G.ins u, e.1 ≠ N)
    (x : Signal α) (s : Nat → Signal α) (h : G.Sol (fun _ => x) s) :
    (G.split v N f₁ f₂).Sol (fun _ => x) (G.splitSig v N f₁ x s) := by
  have key : ∀ u, ∀ e ∈ G.ins u, ∀ n, delay (redirect v N e).2 (G.splitSig v N f₁ x s (redirect v N e).1) n = delay e.2 (s e.1) n := by
    intro u e he n
    by_cases hv : e.1 = v
    · simp [redirect, hv, splitSig]
    · have h1 := hfresh u e he
      simp [redirect, hv, splitSig, h1]
  have hmap : ∀ u n, ((G.ins u).map (redirect v N)).map (fun e => delay e.2 (G.splitSig v N f₁ x s e.1) n) =
      (G.ins u).map (fun e => delay e.2 (s e.1) n) := by
    intro u n; rw [List.map_map]; apply List.map_congr_left; intro e he; exact key u e he n
  intro u n
  by_cases hu : u = N
  · subst hu
    simp only [split, splitSig, if_true, List.map_cons, List.map_nil, List.headD_cons]
    rw [h v n, hf]
    have hvN : v ≠ u := fun e => hN e.symm
    simp [delay, hvN]
  · by_cases huv : u = v
    · subst huv
      simp only [split, hu, if_false, if_true]
      rw [hmap]; simp [splitSig, hu]
    · simp only [split, hu, huv, if_false]
      rw [hmap]; simp only [splitSig, hu, huv, if_false]; exact h u n

/-- One new edge (v → N, no delay); every other node keeps its in-degree and its edge delays. -/
theorem split_ins_new (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (f₂ : α → α) :
    (G.split v N f₁ f₂).ins N = [(v, 0)] := by simp [split]

theorem split_ins_delays (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (f₂ : α → α) (u : Nat) (hu : u ≠ N) :
    ((G.split v N f₁ f₂).ins u).map (·.2) = (G.ins u).map (·.2) := by
  simp only [split, hu, if_false, List.map_map]
  apply List.map_congr_left; intro e _; simp only [Function.comp, redirect]; split <;> rfl

/-! ### Unfolding: totals over the V nodes of a DFG -/

/-- Number of edges and number of delays of the nodes 0 … V − 1. -/
def edgeCount (G : GDFG α) (V : Nat) : Int := sumTo V (fun v => ((G.ins v).length : Int))
def delayCount (G : GDFG α) (V : Nat) : Int := sumTo V (fun v => (((G.ins v).map (fun e => (e.2 : Int))).sum))

private theorem idx (J v q : Nat) (hJ : 0 < J) (hq : q < J) : (v * J + q) / J = v ∧ (v * J + q) % J = q := by
  constructor
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hq, Nat.zero_add]
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- **J-unfolding has J·E edges** (book p. 121: "J times as many nodes and edges"). -/
theorem unfold_edgeCount (G : GDFG α) (J V : Nat) (hJ : 0 < J) :
    (G.unfold J).edgeCount (V * J) = J * G.edgeCount V := by
  simp only [edgeCount]
  rw [sumTo_block, ← sumTo_mul]
  apply sumTo_congr; intro v _
  rw [sumTo_congr J _ (fun _ => ((G.ins v).length : Int)) (fun q hq => by
    simp [GDFG.unfold, (idx J v q hJ hq).1]), sumTo_const]

/-- **J-unfolding keeps the total number of delays** (Property 5.3.1 for the whole graph). -/
theorem unfold_delayCount (G : GDFG α) (J V : Nat) (hJ : 0 < J) :
    (G.unfold J).delayCount (V * J) = G.delayCount V := by
  simp only [delayCount]
  rw [sumTo_block]
  apply sumTo_congr; intro v _
  rw [sumTo_congr J _ (fun q => ((G.ins v).map (fun e => (blockDelay J q e.2 : Int))).sum) (fun q hq => by
    obtain ⟨h1, h2⟩ := idx J v q hJ hq
    simp only [GDFG.unfold, h1, h2, List.map_map]; rfl)]
  rw [sumTo_list_swap]
  congr 1; apply List.map_congr_left; intro e _
  exact unfold_delays J hJ e.2

end GDFG

/-! ### L-parallel FIR: total block delays -/

theorem two_sumTo_id (M : Nat) : 2 * sumTo M (fun j => (j : Int)) = (M : Int) * M - M := by
  induction M with
  | zero => simp [sumTo_zero]
  | succ M ih =>
    rw [sumTo_succ, Int.mul_add, ih, Int.natCast_succ]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega

/-- **Total block delays of the L-parallel M-tap FIR = M(M − 1)/2, for every L** (Fig. 3.10: M = 3 → 3). -/
theorem blockFIR_totalDelays (L M : Nat) (hL : 0 < L) :
    2 * sumTo M (fun j => sumTo L (fun i => (blockDelay L i j : Int))) = (M : Int) * M - M := by
  rw [sumTo_congr M _ (fun j => (j : Int)) (fun j _ => unfold_delays L hL j), two_sumTo_id]


/-! ### Transposed (data-broadcast) FIR: critical path T_M + T_A for every M ≥ 2 -/

namespace DFG

/-- The M-tap data-broadcast (transposed) FIR (Fig. 3.7 for M = 3) as a timing DFG: x = node 0,
    multipliers 1 … M (b₀ … b_{M−1}), adders M + 1 … 2M − 1; adder M + k adds multiplier k to the delayed
    partial sum from adder M + k + 1 (or from multiplier M for the last adder). Output = adder M + 1. -/
def bcastFIR (M tM tA : Nat) : DFG :=
  { numNodes := 2 * M,
    time := fun v => if v = 0 then 0 else if v ≤ M then tM else if v ≤ 2 * M - 1 then tA else 0,
    edges := (List.range M).map (fun k => ({ src := 0, dst := k + 1, delay := 0 } : DFGEdge))
             ++ (List.range (M - 1)).map (fun k => ({ src := k + 1, dst := M + k + 1, delay := 0 } : DFGEdge))
             ++ [{ src := M, dst := 2 * M - 1, delay := 1 }]
             ++ (List.range (M - 2)).map (fun k => ({ src := M + k + 2, dst := M + k + 1, delay := 1 } : DFGEdge)) }

def bcastArr (M tM tA : Nat) (v : Nat) : Nat :=
  if v = 0 then 0 else if v ≤ M then tM else if v ≤ 2 * M - 1 then tM + tA else 0

theorem bcast_zeroEdge (M tM tA u v : Nat) (h : (bcastFIR M tM tA).ZeroEdge u v) :
    (u = 0 ∧ 1 ≤ v ∧ v ≤ M) ∨ (1 ≤ u ∧ u ≤ M - 1 ∧ v = u + M) := by
  obtain ⟨e, he, hs, hd, hw⟩ := h
  simp only [bcastFIR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
  rcases he with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩
  · simp at hs hd; omega
  · simp at hs hd; omega
  · simp at hw
  · simp at hw

/-- **Transposed FIR: the critical path is T_M + T_A for every number of taps M ≥ 2** (book p. 69 for M = 3),
    against T_M + (M − 1)·T_A for the direct form (`fig31_criticalPath`). -/
theorem bcastFIR_criticalPath (M tM tA : Nat) (hM : 2 ≤ M) : (bcastFIR M tM tA).CriticalPath (tM + tA) := by
  refine ⟨?_, [0, 1, M + 1], ?_, ?_⟩
  · apply clockFeasible_of_arrival _ (bcastArr M tM tA)
    · intro v; simp only [bcastFIR, bcastArr]; split <;> (try split) <;> (try split) <;> omega
    · intro u v huv
      rcases bcast_zeroEdge M tM tA u v huv with ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩
      · simp only [bcastFIR, bcastArr, if_true, show v ≠ 0 by omega, h2, if_false]; omega
      · simp only [bcastFIR, bcastArr, show u ≠ 0 by omega, show u ≤ M by omega, show u + M ≠ 0 by omega,
          show ¬ u + M ≤ M by omega, show u + M ≤ 2 * M - 1 by omega, if_true, if_false]; omega
    · intro v; simp only [bcastArr]; split <;> (try split) <;> (try split) <;> omega
  · refine ⟨⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩))), rfl, rfl, rfl⟩,
      ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩))), rfl, by simp, rfl⟩, trivial⟩
  · have h1 : ¬ M + 1 ≤ M := by omega
    have h2 : M + 1 ≤ 2 * M - 1 := by omega
    have h3 : M ≠ 0 := by omega
    simp [pathTime, bcastFIR, h1, h2, h3]

/-- Fig. 3.7 is the M = 3 instance: 12 u.t. with T_M = 10, T_A = 2. -/
theorem bcastFIR_three : (bcastFIR 3 10 2).CriticalPath 12 := bcastFIR_criticalPath 3 10 2 (by decide)

end DFG
end DSP
