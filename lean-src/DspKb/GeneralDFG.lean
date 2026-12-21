/-
  Part 26: retiming, cutset pipelining and fine-grain pipelining on EVERY data-flow graph.

  Before this file, the function-preservation theorems of these three transformations were proved on linear
  graphs only: retiming on SFGs (`SFG.retime_isSol`, Retiming.lean), cutset pipelining on SFGs and on
  single-function DFGs (`SFG.latchCut_response`, `FnDFG.latchCut_response`, Cutset.lean), and fine-grain
  pipelining on the Fig. 3.7/3.8 instance (`FnDFG.fig38_response`, FineGrain.lean). The book states them for any
  DFG: "Retiming is a transformation technique used to change the locations of delay elements in a circuit without
  affecting the input/output characteristics of the circuit" (p. 91 [107]), and "Pipelining is a special case of
  cutset retiming" (p. 99 [115]). Here they are proved on `GDFG α` (Block.lean): any value type α with a zero
  (integers, fixed-point words, floating point, bit vectors, tuples), any node functions (linear or not, any number
  of inputs), loops, any delays.

  * `GDFG.retime_sol`: with a feasible retiming r (w_r(e) = w(e) + r(V) − r(U) ≥ 0, p. 94), every behaviour s of G
    gives the behaviour v ↦ z^{−r(v)} s_v of the retimed DFG. The one extra hypothesis, needed only for nonlinear
    nodes, is that a node with r(v) > 0 maps all-zero inputs to zero: registers start at zero, so during the first
    r(v) samples that node sees zeros. `retime_needs_zero` shows the hypothesis cannot be dropped. Linear nodes
    (every SFG node) satisfy it automatically.
  * `GDFG.retime_sol_io`: if no node with r(v) > 0 reads the external input, the input stays as it is; a node with
    r(v) = 0 (in particular the output, when r(output) = 0) keeps its signal exactly.
  * `GDFG.pipeline_sol`: cutset pipelining on any feed-forward cut is the retiming r = k outside the cut, so k
    latches on every cutset edge delay every node outside the cut (the output side) by exactly k samples.
    `GDFG.pipeline_ins_cut` / `pipeline_ins_same`: exactly k delays are added to each cutset edge and none to any
    other edge.
  * `GDFG.fineGrain_sol`: fine-grain pipelining on any DFG = node split (`GDFG.split_sol`) then cutset pipelining.
  * `GDFG.retime_unique`: when the retimed DFG is determinate (one behaviour per input, e.g. every loop holds a
    delay), its behaviour IS the delayed one.
-/
import DspKb.Formulas

set_option linter.unusedSectionVars false

namespace DSP
namespace GDFG

variable {α : Type} [Zero α]

/-! ### Retiming (Ch. 4, eq. 4.1) on any DFG -/

/-- Retimed DFG, eq. (4.1): edge U → V with w delays gets w + r(V) − r(U) delays (r as natural numbers: every
    feasible integer retiming is one after adding a constant, Property 4.2.4, `retime_shift`). -/
def retime (G : GDFG α) (r : Nat → Nat) : GDFG α where
  ins v := (G.ins v).map (fun e => (e.1, e.2 + r v - r e.1))
  fn := G.fn

/-- Feasible retiming (p. 94): w_r(e) = w(e) + r(V) − r(U) ≥ 0 on every edge. -/
def Feasible (G : GDFG α) (r : Nat → Nat) : Prop := ∀ v, ∀ e ∈ G.ins v, r e.1 ≤ e.2 + r v

/-- Node v maps all-zero inputs (external and edges) to zero. Every linear node does. -/
def ZeroAt (G : GDFG α) (v : Nat) : Prop := G.fn v 0 ((G.ins v).map (fun _ => 0)) = 0

/-- The retimed node signals: node v delayed by r(v) samples. -/
def retimeSig (r : Nat → Nat) (s : Nat → Signal α) : Nat → Signal α := fun v => delay (r v) (s v)

theorem delay_lt_zero (d : Nat) (x : Signal α) (n : Nat) (h : n < d) : delay d x n = 0 := by
  simp only [delay]; rw [if_neg (by omega)]

/-- **Retiming preserves the behaviour of any DFG** (loops, nonlinear nodes, any value type). -/
theorem retime_sol (G : GDFG α) (r : Nat → Nat) (hf : G.Feasible r) (h0 : ∀ v, 0 < r v → G.ZeroAt v)
    (inp : Nat → Signal α) (s : Nat → Signal α) (hs : G.Sol inp s) :
    (G.retime r).Sol (fun v => delay (r v) (inp v)) (retimeSig r s) := by
  intro v n
  simp only [retime, retimeSig, List.map_map]
  by_cases hn : r v ≤ n
  · conv => lhs; simp only [delay, if_pos hn]; rw [hs v (n - r v)]
    simp only [delay, if_pos hn]
    congr 1
    apply List.map_congr_left
    intro e he
    have hfe := hf v e he
    simp only [Function.comp]
    by_cases h2 : e.2 ≤ n - r v
    · rw [if_pos h2, if_pos (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2]; split <;> (try split) <;> first | rfl | omega
  · have hr : 0 < r v := by omega
    rw [delay_lt_zero _ _ _ (by omega), delay_lt_zero _ _ _ (by omega)]
    have := h0 v hr
    simp only [ZeroAt] at this
    have hm : (G.ins v).map (fun e => delay (e.2 + r v - r e.1) (delay (r e.1) (s e.1)) n) =
        (G.ins v).map (fun _ => (0 : α)) := by
      apply List.map_congr_left
      intro e he
      have hfe := hf v e he
      rw [delay_delay, Nat.sub_add_cancel (by omega)]
      exact delay_lt_zero _ _ _ (by omega)
    simp only [Function.comp_def] at hm ⊢
    rw [hm, this]

/-- With r = 0 on every node that reads the external input, the retimed DFG runs on the same input. -/
theorem retime_sol_io (G : GDFG α) (r : Nat → Nat) (hf : G.Feasible r) (h0 : ∀ v, 0 < r v → G.ZeroAt v)
    (hin : ∀ v, 0 < r v → ∀ a b l, G.fn v a l = G.fn v b l)
    (inp : Nat → Signal α) (s : Nat → Signal α) (hs : G.Sol inp s) :
    (G.retime r).Sol inp (retimeSig r s) := by
  intro v n
  rw [retime_sol G r hf h0 inp s hs v n]
  by_cases hr : 0 < r v
  · exact hin v hr _ _ _
  · have : r v = 0 := by omega
    simp only [retime, this, delay_zero]

/-- A node with r(v) = 0 (e.g. the output) keeps its signal exactly. -/
theorem retimeSig_zero (r : Nat → Nat) (s : Nat → Signal α) (v : Nat) (h : r v = 0) : retimeSig r s v = s v := by
  simp [retimeSig, h]

/-- If the retimed DFG is determinate, its behaviour is the delayed behaviour of G. -/
theorem retime_unique (G : GDFG α) (r : Nat → Nat) (hf : G.Feasible r) (h0 : ∀ v, 0 < r v → G.ZeroAt v)
    (inp : Nat → Signal α) (s : Nat → Signal α) (hs : G.Sol inp s)
    (hdet : ∀ S S', (G.retime r).Sol (fun v => delay (r v) (inp v)) S →
      (G.retime r).Sol (fun v => delay (r v) (inp v)) S' → S = S')
    (S : Nat → Signal α) (hS : (G.retime r).Sol (fun v => delay (r v) (inp v)) S) : S = retimeSig r s :=
  hdet _ _ hS (retime_sol G r hf h0 inp s hs)

/-- Why `ZeroAt` is needed for nonlinear nodes: node 1 computes (input of edge) + 1. Retiming it by one sample
    puts a register (initial value 0) in front of it, so at n = 0 it outputs 0 + 1 = 1, while the delayed original
    is 0. There is no behaviour of the retimed DFG equal to the delayed original. -/
def offsetG : GDFG Int where
  ins v := if v = 1 then [(0, 0)] else []
  fn v a l := if v = 1 then l.headD 0 + 1 else a

/-- With zero input, node 0 is 0 and node 1 is 1 at every sample: this is the behaviour of `offsetG`. -/
theorem offsetG_sol : offsetG.Sol (fun _ _ => 0) (fun v _ => if v = 1 then (1 : Int) else 0) := by
  intro v n
  by_cases h : v = 1
  · subst h; simp [offsetG, delay]
  · simp [offsetG, h]

theorem retime_needs_zero :
    ¬ (offsetG.retime (fun v => if v = 1 then 1 else 0)).Sol (fun v => delay (if v = 1 then 1 else 0) (fun _ => (0 : Int)))
      (retimeSig (fun v => if v = 1 then 1 else 0) (fun v _ => if v = 1 then (1 : Int) else 0)) := by
  intro h
  have := h 1 0
  simp [retime, retimeSig, offsetG, delay] at this

/-! ### Cutset pipelining (§3.2, p. 99: a special case of cutset retiming) on any DFG -/

/-- Feed-forward cut: no edge enters the node set S from outside (every cutset edge goes from S to the rest). -/
def FeedForward (G : GDFG α) (S : Nat → Bool) : Prop := ∀ v, S v = true → ∀ e ∈ G.ins v, S e.1 = true

/-- k-level pipelining on the cut S: retiming by k outside S. -/
def pipeline (G : GDFG α) (S : Nat → Bool) (k : Nat) : GDFG α := G.retime (fun v => if S v then 0 else k)

theorem pipeline_feasible (G : GDFG α) (S : Nat → Bool) (k : Nat) (hff : G.FeedForward S) :
    G.Feasible (fun v => if S v then 0 else k) := by
  intro v e he
  by_cases hv : S v = true
  · simp [hv, hff v hv e he]
  · have hv' : S v = false := by simpa using hv
    by_cases hu : S e.1 = true <;> simp_all

/-- Exactly k delays are added on every cutset edge (source in S, destination outside) … -/
theorem pipeline_ins_cut (S : Nat → Bool) (k v : Nat) (e : Nat × Nat)
    (hv : S v = false) (hu : S e.1 = true) :
    (e.1, e.2 + (if S v then 0 else k) - (if S e.1 then 0 else k)) = (e.1, e.2 + k) := by
  simp [hv, hu]

/-- … and none on any edge that does not cross the cut. -/
theorem pipeline_ins_same (S : Nat → Bool) (k v : Nat) (e : Nat × Nat) (h : S v = S e.1) :
    (e.1, e.2 + (if S v then 0 else k) - (if S e.1 then 0 else k)) = e := by
  rw [h]; split <;> simp

/-- **Cutset pipelining preserves the behaviour of any DFG**: on a feed-forward cut, k latches on every cutset
    edge leave the input side as it is and delay every node of the output side by exactly k samples. Needed:
    nodes on the output side map zeros to zero and do not read the external input. -/
theorem pipeline_sol (G : GDFG α) (S : Nat → Bool) (k : Nat) (hff : G.FeedForward S)
    (h0 : ∀ v, S v = false → G.ZeroAt v) (hin : ∀ v, S v = false → ∀ a b l, G.fn v a l = G.fn v b l)
    (inp : Nat → Signal α) (s : Nat → Signal α) (hs : G.Sol inp s) :
    (G.pipeline S k).Sol inp (fun v => if S v then s v else delay k (s v)) := by
  have hpos : ∀ v, 0 < (if S v then 0 else k) → S v = false := by
    intro v h; cases hv : S v <;> simp_all
  have := retime_sol_io G _ (pipeline_feasible G S k hff) (fun v h => h0 v (hpos v h))
    (fun v h => hin v (hpos v h)) inp s hs
  have e : retimeSig (fun v => if S v then 0 else k) s = (fun v => if S v then s v else delay k (s v)) := by
    funext v; cases hv : S v <;> simp [retimeSig, hv]
  rw [e] at this; exact this

/-! ### Fine-grain pipelining (§3.2.2) on any DFG: split a node, then pipeline across the split -/

/-- **Fine-grain pipelining preserves the behaviour of any DFG**: split v into f₁ (at v) and f₂ (at the new node N),
    then pipeline on any feed-forward cut of the split graph; the output side is delayed by k samples. -/
theorem fineGrain_sol (G : GDFG α) (v N : Nat) (f₁ : α → List α → α) (f₂ : α → α)
    (hf : ∀ a l, G.fn v a l = f₂ (f₁ a l)) (hN : N ≠ v) (hfresh : ∀ u, ∀ e ∈ G.ins u, e.1 ≠ N)
    (S : Nat → Bool) (k : Nat) (hff : (G.split v N f₁ f₂).FeedForward S)
    (h0 : ∀ u, S u = false → (G.split v N f₁ f₂).ZeroAt u)
    (hin : ∀ u, S u = false → ∀ a b l, (G.split v N f₁ f₂).fn u a l = (G.split v N f₁ f₂).fn u b l)
    (x : Signal α) (s : Nat → Signal α) (hs : G.Sol (fun _ => x) s) :
    ((G.split v N f₁ f₂).pipeline S k).Sol (fun _ => x)
      (fun u => if S u then G.splitSig v N f₁ x s u else delay k (G.splitSig v N f₁ x s u)) :=
  pipeline_sol _ S k hff h0 hin _ _ (split_sol G v N f₁ f₂ hf hN hfresh x s hs)

end GDFG
end DSP
