/-
  Part 20: IIR (recursive) signal-flow graphs, and which transformations stay valid on them.
  Parhi §1.2.1 (FIR vs IIR), §3.5 (printed p. 82 [99]): "This chapter has addressed the methodologies of
  pipelining and parallel processing in the context of nonrecursive digital filters … Pipelining and parallel
  processing of recursive digital filters using look-ahead techniques are addressed in Chapter 10."
  Problems 3.2 and 3.8 (p. 83–85 [100–102]) are IIR filters; Ch. 2 (iteration bound) and Ch. 4 (retiming)
  treat loops.

  THE IIR PROBLEM. An IIR SFG has loops, so the signal at a node depends on its own past. The FIR
  semantics `SFG.nodeSignal x numNodes` unrolls only `numNodes` branches, which is exact for acyclic graphs
  but truncates a loop. Here:

  * `Causal g rank`: every branch WITHOUT a delay goes up in a rank (< numNodes), i.e. every loop holds at
    least one delay (no delay-free loop, Parhi §2.2). This is exactly what makes an IIR SFG computable.
  * `nodeSignal_stable`: for a causal SFG, unrolling more than n·numNodes + rank(v) branches no longer changes
    the signal at node v and time n. So `iirSig g x v n := nodeSignal x ((n+1)·numNodes) v n` is the signal.
  * `iirSig_input`, `iirSig_eq`: it satisfies the node equations (input node carries x, every other node is
    the sum of gain · z^-delay of its predecessors) and `sol_unique`: it is the ONLY signal assignment that
    does. So the definition is the IIR filter, not an approximation.
  * `acyclic_response`: on an acyclic (FIR) SFG it agrees with the old `response`: nothing proved for FIR is lost.

  TRANSFORMATIONS ON IIR SFGs
  * Transposition: VALID (`transpose_iirResponse`, `Causal.transpose`): flow-graph reversal keeps the
    transfer function of every causal SFG, loops included (same walk-sum argument, any unrolling depth).
  * Feed-forward cutset pipelining: VALID (`latchCut_iirResponse`): latches on a feed-forward cutset delay
    the output by one sample, for IIR too.
  * … but it NEVER touches a loop (`ffCut_loop_uncut`, `latchCut_fixes_loops`): a loop crosses no feed-forward
    cutset, so the loop delays and loop computation time stay the same; pipelining cannot go below the loop
    (iteration) bound. A cut through a loop is not feed-forward (`loop_cut_not_feedForward`) and latches
    on it change the function (`iir1Cut_invalid`). Fine-grain pipelining of a node in a loop is the same case.
  * Fast FIR (FFA) and block FIR (`blockConv`, Fig. 3.18): NOT APPLICABLE: they implement firSpec of a finite
    tap list, and a first-order IIR with a ≠ 0 equals no finite FIR (`iir1_not_fir`).
  * Unfolding / parallel processing: VALID for any DFG with loops (`unfold_sol`, Block.lean), but the loops
    are unfolded, not removed. Look-ahead parallel IIR: VALID (`blockIIR1_correct`, Ch. 10).
  * Retiming (Ch. 4) moves delays around loops without changing their total: Retiming.lean.
-/
import DspKb.Cutset
import DspKb.Block

namespace DSP
namespace SFG

set_option linter.unusedSectionVars false

/-- **Causality / no delay-free loop**: every branch without delay goes strictly up in `rank`, and every
    rank is below `numNodes`. Equivalent to: the delay-free branches form an acyclic graph. -/
def Causal (g : SFG Int) (rank : Nat → Nat) : Prop :=
  (∀ v, rank v < g.numNodes) ∧ ∀ b ∈ g.branches, b.delay = 0 → rank b.src < rank b.dst

/-- Acyclic (FIR) SFGs: EVERY branch goes up in rank. -/
def Acyclic (g : SFG Int) (rank : Nat → Nat) : Prop :=
  (∀ v, rank v < g.numNodes) ∧ ∀ b ∈ g.branches, rank b.src < rank b.dst

theorem Acyclic.causal {g : SFG Int} {rank : Nat → Nat} (h : g.Acyclic rank) : g.Causal rank :=
  ⟨h.1, fun b hb _ => h.2 b hb⟩

private theorem delay_eq_of (d : Nat) (F G : Signal Int) (n : Nat) (h : d ≤ n → F (n - d) = G (n - d)) :
    delay d F n = delay d G n := by
  simp only [delay]; split <;> simp_all

/-- (n − d)·N + N ≤ n·N when 1 ≤ d ≤ n. -/
private theorem shift_le (n d N : Nat) (hd : 1 ≤ d) (hdn : d ≤ n) : (n - d) * N + N ≤ n * N := by
  have : n - d + 1 ≤ n := by omega
  have h := Nat.mul_le_mul_right N this
  rw [Nat.succ_mul] at h; exact h

/-- **Unrolling stabilizes** (causal SFG): past n·N + rank v + 1 unrollings the signal at (v, n) is fixed. -/
theorem nodeSignal_stable (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int) :
    ∀ m v n, n * g.numNodes + rank v + 1 ≤ m → g.nodeSignal x (m + 1) v n = g.nodeSignal x m v n := by
  intro m
  induction m with
  | zero => intro v n h; omega
  | succ m ih =>
    intro v n h
    by_cases hv : v = g.input
    · subst hv; rw [nodeSignal_input, nodeSignal_input]
    rw [nodeSignal_succ _ _ _ _ _ hv, nodeSignal_succ _ _ _ _ _ hv]
    apply lsum_congr
    intro b hb
    by_cases hd : b.dst = v
    · simp only [hd, if_true]
      congr 1
      apply delay_eq_of
      intro hdn
      apply ih
      by_cases h0 : b.delay = 0
      · have := hc.2 b hb h0; rw [hd] at this; rw [h0, Nat.sub_zero]; omega
      · have := shift_le n b.delay g.numNodes (by omega) hdn
        have := hc.1 b.src
        omega
    · simp [hd]

theorem nodeSignal_stable_ge (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int)
    (v n m : Nat) (hm : n * g.numNodes + rank v + 1 ≤ m) :
    g.nodeSignal x m v n = g.nodeSignal x (n * g.numNodes + rank v + 1) v n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n * g.numNodes + rank v + 1 + k := ⟨m - (n * g.numNodes + rank v + 1), by omega⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, nodeSignal_stable g rank hc x _ v n (by omega), ih (by omega)]

/-- The signal of a causal (possibly recursive) SFG at node `v`, time `n`. -/
def iirSig (g : SFG Int) (x : Signal Int) (v n : Nat) : Int := g.nodeSignal x ((n + 1) * g.numNodes) v n

/-- Input–output behaviour of a causal SFG (FIR or IIR). -/
def iirResponse (g : SFG Int) (x : Signal Int) : Signal Int := fun n => g.iirSig x g.output n

theorem iirSig_of_ge (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int)
    (v n m : Nat) (hm : n * g.numNodes + rank v + 1 ≤ m) : g.nodeSignal x m v n = g.iirSig x v n := by
  have := hc.1 v
  simp only [iirSig]
  rw [nodeSignal_stable_ge g rank hc x v n m hm,
    nodeSignal_stable_ge g rank hc x v n ((n + 1) * g.numNodes) (by rw [Nat.succ_mul]; omega)]

theorem iirSig_input (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int) (n : Nat) :
    g.iirSig x g.input n = x n := by
  have := hc.1 g.input
  simp only [iirSig]
  obtain ⟨m, hm⟩ : ∃ m, (n + 1) * g.numNodes = m + 1 := ⟨(n + 1) * g.numNodes - 1, by rw [Nat.succ_mul]; omega⟩
  rw [hm, nodeSignal_input]

/-- **The node equations hold**: every non-input node is the sum of gain · z^-delay of its predecessors. -/
theorem iirSig_eq (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int) (v n : Nat)
    (hv : v ≠ g.input) :
    g.iirSig x v n = (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (g.iirSig x b.src) n else 0)).sum := by
  have hrv := hc.1 v
  obtain ⟨m, hm⟩ : ∃ m, (n + 1) * g.numNodes = m + 1 := ⟨(n + 1) * g.numNodes - 1, by rw [Nat.succ_mul]; omega⟩
  have hm' : m = n * g.numNodes + g.numNodes - 1 := by rw [Nat.succ_mul] at hm; omega
  simp only [iirSig] at *
  rw [hm, nodeSignal_succ _ _ _ _ _ hv]
  apply lsum_congr
  intro b hb
  by_cases hd : b.dst = v
  · simp only [hd, if_true]
    congr 1
    apply delay_eq_of
    intro hdn
    apply iirSig_of_ge g rank hc x
    by_cases h0 : b.delay = 0
    · have := hc.2 b hb h0; rw [hd] at this; rw [h0, Nat.sub_zero]; omega
    · have := shift_le n b.delay g.numNodes (by omega) hdn
      have := hc.1 b.src
      omega
  · simp [hd]

/-- A signal assignment solving the node equations of `g` for input `x`. -/
def IsSol (g : SFG Int) (x : Signal Int) (s : Nat → Signal Int) : Prop :=
  (∀ n, s g.input n = x n) ∧ ∀ v, v ≠ g.input → ∀ n,
    s v n = (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (s b.src) n else 0)).sum

theorem iirSig_isSol (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int) :
    g.IsSol x (g.iirSig x) :=
  ⟨iirSig_input g rank hc x, fun v hv n => iirSig_eq g rank hc x v n hv⟩

/-- **Uniqueness**: a causal SFG has exactly one behaviour per input, so `iirSig` is THE IIR filter. -/
theorem sol_unique (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (x : Signal Int)
    (s : Nat → Signal Int) (hs : g.IsSol x s) : s = g.iirSig x := by
  have key : ∀ K v n, n * g.numNodes + rank v < K → s v n = g.iirSig x v n := by
    intro K
    induction K with
    | zero => intro v n h; omega
    | succ K ih =>
      intro v n hK
      by_cases hv : v = g.input
      · subst hv; rw [hs.1, iirSig_input g rank hc]
      rw [hs.2 v hv n, iirSig_eq g rank hc x v n hv]
      apply lsum_congr
      intro b hb
      by_cases hd : b.dst = v
      · simp only [hd, if_true]
        congr 1
        apply delay_eq_of
        intro hdn
        by_cases h0 : b.delay = 0
        · have := hc.2 b hb h0; rw [hd] at this
          exact ih _ _ (by rw [h0, Nat.sub_zero]; omega)
        · have := shift_le n b.delay g.numNodes (by omega) hdn
          have := hc.1 b.src
          exact ih _ _ (by omega)
      · simp [hd]
  funext v n; exact key _ v n (Nat.lt_succ_self _)

/-- For an acyclic (FIR) SFG, unrolling `rank v + 1` branches is already exact … -/
theorem nodeSignal_stable_acyclic (g : SFG Int) (rank : Nat → Nat) (ha : g.Acyclic rank) (x : Signal Int) :
    ∀ m v, rank v + 1 ≤ m → g.nodeSignal x (m + 1) v = g.nodeSignal x m v := by
  intro m
  induction m with
  | zero => intro v h; omega
  | succ m ih =>
    intro v h; funext n
    by_cases hv : v = g.input
    · subst hv; rw [nodeSignal_input, nodeSignal_input]
    rw [nodeSignal_succ _ _ _ _ _ hv, nodeSignal_succ _ _ _ _ _ hv]
    apply lsum_congr
    intro b hb
    by_cases hd : b.dst = v
    · have := ha.2 b hb; rw [hd] at this
      simp only [hd, if_true, ih b.src (by omega)]
    · simp [hd]

theorem nodeSignal_acyclic_ge (g : SFG Int) (rank : Nat → Nat) (ha : g.Acyclic rank) (x : Signal Int)
    (v m : Nat) (hm : rank v + 1 ≤ m) : g.nodeSignal x m v = g.nodeSignal x (rank v + 1) v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = rank v + 1 + k := ⟨m - (rank v + 1), by omega⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, nodeSignal_stable_acyclic g rank ha x _ v (by omega), ih (by omega)]

/-- … so on FIR SFGs the IIR semantics is the old `response`: every FIR result carries over. -/
theorem acyclic_response (g : SFG Int) (rank : Nat → Nat) (ha : g.Acyclic rank) (x : Signal Int) :
    g.iirResponse x = g.response x := by
  funext n
  have := ha.1 g.output
  simp only [iirResponse, iirSig, response]
  rw [nodeSignal_acyclic_ge g rank ha x g.output ((n + 1) * g.numNodes) (by rw [Nat.succ_mul]; omega),
    nodeSignal_acyclic_ge g rank ha x g.output g.numNodes (by omega)]

/-! ### Transposition is valid for IIR -/

/-- Transposition at every unrolling depth (the walk-sum argument of `transpose_response` needs no
    acyclicity). -/
theorem transpose_nodeSignal (g : SFG Int)
    (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (hsink : ∀ b ∈ g.branches, b.src ≠ g.output)
    (x : Signal Int) (f : Nat) :
    g.transpose.nodeSignal x f g.transpose.output = g.nodeSignal x f g.output := by
  have hsrcT : ∀ b ∈ g.transpose.branches, b.dst ≠ g.transpose.input := by
    intro b hb
    simp only [transpose, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact hsink b0 hb0
  funext n
  rw [nodeSignal_eq_walks g hsrc x, nodeSignal_eq_walks _ hsrcT x]
  apply congrArg
  funext m
  show walkSum (g.branches.map Branch.swap) g.output x m g.input n = _
  rw [walkSum_swap, ← walkSum_eq_back]

/-- The transposed graph is causal too (reverse the ranks). -/
theorem Causal.transpose {g : SFG Int} {rank : Nat → Nat} (hc : g.Causal rank) :
    g.transpose.Causal (fun v => g.numNodes - 1 - rank v) := by
  refine ⟨fun v => ?_, fun b hb h0 => ?_⟩
  · have := hc.1 v; simp only [SFG.transpose]; omega
  · simp only [SFG.transpose, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have := hc.2 b0 hb0 h0
    have := hc.1 b0.dst
    simp only; omega

/-- **Transposition is valid for IIR SFGs**: same output for every input (book §1.4.2; e.g. direct form II
    and its transposed form). -/
theorem transpose_iirResponse (g : SFG Int)
    (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (hsink : ∀ b ∈ g.branches, b.src ≠ g.output)
    (x : Signal Int) : g.transpose.iirResponse x = g.iirResponse x := by
  funext n
  simp only [iirResponse, iirSig]
  show g.transpose.nodeSignal x ((n + 1) * g.numNodes) g.transpose.output n = _
  rw [transpose_nodeSignal g hsrc hsink x]

/-! ### Feed-forward cutset pipelining on IIR SFGs -/

theorem Causal.latchCut {g : SFG Int} {rank : Nat → Nat} (hc : g.Causal rank) (S : Nat → Bool) :
    (g.latchCut S).Causal rank := by
  refine ⟨hc.1, fun b hb h0 => ?_⟩
  simp only [SFG.latchCut, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  by_cases hcr : Crosses S b0.src b0.dst = true
  · simp [hcr] at h0
  · simp only [hcr, Bool.false_eq_true, if_false] at h0 ⊢
    exact hc.2 b0 hb0 h0

/-- **Feed-forward cutset pipelining is valid for IIR**: one latch on every edge of a feed-forward cutset
    (input inside, output outside) delays the output by exactly one sample. -/
theorem latchCut_iirResponse (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) (S : Nat → Bool)
    (hff : g.FeedForward S) (hin : S g.input = true) (hout : S g.output = false) (x : Signal Int) :
    (g.latchCut S).iirResponse x = delay 1 (g.iirResponse x) := by
  funext n
  simp only [iirResponse]
  show (g.latchCut S).nodeSignal x ((n + 1) * g.numNodes) g.output n = _
  rw [latchCut_nodeSignal g S hff hin x]
  simp only [hout, Bool.false_eq_true, if_false]
  apply delay_eq_of
  intro _
  have := hc.1 g.output
  have := Nat.mul_le_mul_right g.numNodes (show n - 1 ≤ n by omega)
  exact iirSig_of_ge g rank hc x _ _ _ (by rw [Nat.succ_mul]; omega)

/-! ### Loops never cross a feed-forward cutset -/

/-- `WalkFrom g u w v`: the branch list `w` is a walk of `g` from node `u` to node `v`. -/
def WalkFrom (g : SFG Int) : Nat → List (Branch Int) → Nat → Prop
  | u, [], v => u = v
  | u, b :: bs, v => b ∈ g.branches ∧ b.src = u ∧ WalkFrom g b.dst bs v

/-- A loop: a non-empty closed walk. -/
def IsLoop (g : SFG Int) (u : Nat) (w : List (Branch Int)) : Prop := w ≠ [] ∧ g.WalkFrom u w u

theorem walk_out (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) :
    ∀ w u v, g.WalkFrom u w v → S u = false → S v = false ∧ ∀ b ∈ w, S b.src = false ∧ S b.dst = false := by
  intro w
  induction w with
  | nil => intro u v h hu; simp only [WalkFrom] at h; subst h; exact ⟨hu, by simp⟩
  | cons b bs ih =>
    intro u v h hu
    obtain ⟨hb, hs, hw⟩ := h
    have hd : S b.dst = false := by
      cases hdd : S b.dst
      · rfl
      · have := hff b hb hdd; rw [hs, hu] at this; exact absurd this (by simp)
    obtain ⟨hv, hall⟩ := ih b.dst v hw hd
    refine ⟨hv, fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ⟨hs ▸ hu, hd⟩
    · exact hall b' hb'

theorem walk_in (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) :
    ∀ w u v, g.WalkFrom u w v → S v = true → S u = true ∧ ∀ b ∈ w, S b.src = true ∧ S b.dst = true := by
  intro w
  induction w with
  | nil => intro u v h hv; simp only [WalkFrom] at h; subst h; exact ⟨hv, by simp⟩
  | cons b bs ih =>
    intro u v h hv
    obtain ⟨hb, hs, hw⟩ := h
    obtain ⟨hd, hall⟩ := ih b.dst v hw hv
    have hsrc := hff b hb hd
    refine ⟨hs ▸ hsrc, fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ⟨hsrc, hd⟩
    · exact hall b' hb'

/-- **No loop crosses a feed-forward cutset**: every branch of every loop lies on one side of the cut. -/
theorem ffCut_loop_uncut (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) (u : Nat)
    (w : List (Branch Int)) (hl : g.WalkFrom u w u) : ∀ b ∈ w, Crosses S b.src b.dst = false := by
  intro b hb
  cases hu : S u
  · obtain ⟨_, hall⟩ := walk_out g S hff w u u hl hu
    simp [Crosses, (hall b hb).1, (hall b hb).2]
  · obtain ⟨_, hall⟩ := walk_in g S hff w u u hl hu
    simp [Crosses, (hall b hb).1, (hall b hb).2]

/-- Hence feed-forward pipelining leaves every loop branch (gain and delays) untouched: the loop bound
    (iteration bound, Ch. 2) cannot be reduced by feed-forward cutset or fine-grain pipelining. -/
theorem latchCut_fixes_loops (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) (u : Nat)
    (w : List (Branch Int)) (hl : g.WalkFrom u w u) :
    ∀ b ∈ w, (if Crosses S b.src b.dst then { b with delay := b.delay + 1 } else b) = b := by
  intro b hb; simp [ffCut_loop_uncut g S hff u w hl b hb]

/-- A cut that separates two nodes of a loop is never feed-forward. -/
theorem loop_cut_not_feedForward (g : SFG Int) (S : Nat → Bool) (u : Nat) (w : List (Branch Int))
    (hl : g.WalkFrom u w u) (b : Branch Int) (hb : b ∈ w) (hc : Crosses S b.src b.dst = true) :
    ¬ g.FeedForward S := fun hff => by rw [ffCut_loop_uncut g S hff u w hl b hb] at hc; exact absurd hc (by simp)

/-! ### First-order IIR filter, Parhi eq. (2.?)/Fig. 4.1-style loop: v(n) = x(n) + a·v(n − 1)

  Nodes: 0 input x, 1 adder v, 2 the loop multiplier output a·v(n−1), 3 output y = v.
  Loop: 1 → 2 (gain a, one delay), 2 → 1 (gain 1). -/

def iir1SFG (a : Int) : SFG Int :=
  { numNodes := 4, input := 0, output := 3,
    branches := [⟨0, 1, 1, 0⟩, ⟨1, 2, a, 1⟩, ⟨2, 1, 1, 0⟩, ⟨1, 3, 1, 0⟩] }

def iir1Rank : Nat → Nat := fun v => if v = 0 then 0 else if v = 2 then 1 else if v = 1 then 2 else 3

theorem iir1_causal (a : Int) : (iir1SFG a).Causal iir1Rank := by
  refine ⟨fun v => ?_, fun b hb h0 => ?_⟩
  · simp only [iir1Rank, iir1SFG]; split <;> (try split) <;> (try split) <;> omega
  · simp only [iir1SFG, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp_all [iir1Rank]

theorem iir1_branches (a : Int) : (iir1SFG a).branches = [⟨0, 1, 1, 0⟩, ⟨1, 2, a, 1⟩, ⟨2, 1, 1, 0⟩, ⟨1, 3, 1, 0⟩] := rfl

/-- The loop 1 → 2 → 1. -/
theorem iir1_loop (a : Int) : (iir1SFG a).WalkFrom 1 [⟨1, 2, a, 1⟩, ⟨2, 1, 1, 0⟩] 1 := by
  simp [WalkFrom, iir1SFG]

/-- The node equations of the first-order IIR: v(n) = x(n) + a·v(n − 1), y = v. -/
theorem iir1_eqs (a : Int) (x : Signal Int) (n : Nat) :
    (iir1SFG a).iirSig x 1 n = x n + a * (if 1 ≤ n then (iir1SFG a).iirSig x 1 (n - 1) else 0) ∧
    (iir1SFG a).iirResponse x n = (iir1SFG a).iirSig x 1 n := by
  have hc := iir1_causal a
  have h1 := iirSig_eq _ _ hc x 1 n (by simp [iir1SFG])
  have h3 := iirSig_eq _ _ hc x 3 n (by simp [iir1SFG])
  have h0 : ∀ m, (iir1SFG a).iirSig x 0 m = x m := iirSig_input _ _ hc x
  have h2' : ∀ m, (iir1SFG a).iirSig x 2 m = a * (if 1 ≤ m then (iir1SFG a).iirSig x 1 (m - 1) else 0) := by
    intro m
    rw [iirSig_eq _ _ hc x 2 m (by simp [iir1SFG])]
    simp [iir1_branches, delay]
  constructor
  · rw [h1]; simp [iir1_branches, delay, h0, h2']
  · show (iir1SFG a).iirSig x 3 n = _
    rw [h3]; simp [iir1_branches, delay]

/-- **The IIR SFG computes Block.iir1** (y(n+1) = a·y(n) + u(n), eq. 10.50 form): v(n) = iir1 a x (n + 1). -/
theorem iir1SFG_response (a : Int) (x : Signal Int) (n : Nat) : (iir1SFG a).iirResponse x n = iir1 a x (n + 1) := by
  rw [(iir1_eqs a x n).2]
  induction n with
  | zero => rw [(iir1_eqs a x 0).1]; simp [iir1]
  | succ n ih => rw [(iir1_eqs a x (n + 1)).1]; simp [iir1, ih, Int.add_comm]

theorem iir1_impulse (a : Int) (n : Nat) : iir1 a impulse (n + 1) = a ^ n := by
  induction n with
  | zero => simp [iir1, impulse]
  | succ n ih => rw [iir1, ih]; simp [impulse, Int.pow_succ, Int.mul_comm]

private theorem ipow_ne_zero (a : Int) (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by simp
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_ne_zero (ipow_ne_zero a ha n) ha

/-- **An IIR filter is no FIR filter**: for a ≠ 0 the first-order IIR equals no finite-tap `firSpec b`.
    So FIR-only structures (direct/transposed FIR, block FIR, fast FIR / FFA, Fig. 3.18) cannot implement it. -/
theorem iir1_not_fir (a : Int) (ha : a ≠ 0) (b : List Int) : firSpec b ≠ (iir1SFG a).iirResponse := by
  intro h
  have e := congrFun (congrFun h impulse) b.length
  rw [firSpec_impulse, iir1SFG_response, iir1_impulse] at e
  have : coeffs b b.length = 0 := coeffs_finite b b.length (Nat.le_refl _)
  rw [this] at e
  exact ipow_ne_zero a ha _ e.symm

/-! ### A latch inside the loop changes the function (cut S = {0, 1}: not feed-forward) -/

def iir1Cut : Nat → Bool := fun v => v == 0 || v == 1

theorem iir1Cut_not_feedForward (a : Int) : ¬ (iir1SFG a).FeedForward iir1Cut :=
  loop_cut_not_feedForward _ _ 1 _ (iir1_loop a) ⟨1, 2, a, 1⟩ (by simp) (by simp [Crosses, iir1Cut])

theorem iir1_impulse_values : (List.range 6).map ((iir1SFG 2).iirResponse impulse) = [1, 2, 4, 8, 16, 32] := by decide

theorem iir1Cut_impulse_values :
    (List.range 6).map (((iir1SFG 2).latchCut iir1Cut).iirResponse impulse) = [0, 1, 0, 0, 2, 0] := by decide

/-- **Latches on a loop cutset are invalid**: the result is not the IIR output delayed by any number of samples. -/
theorem iir1Cut_invalid : ∀ k, ((iir1SFG 2).latchCut iir1Cut).iirResponse impulse ≠ delay k ((iir1SFG 2).iirResponse impulse) := by
  intro k h
  have e1 := congrFun h 1
  have e4 := congrFun h 4
  have v1 : ((iir1SFG 2).latchCut iir1Cut).iirResponse impulse 1 = 1 := by decide
  have v4 : ((iir1SFG 2).latchCut iir1Cut).iirResponse impulse 4 = 2 := by decide
  have f : ∀ m, (iir1SFG 2).iirResponse impulse m = 2 ^ m := fun m => by rw [iir1SFG_response, iir1_impulse]
  rw [v1] at e1; rw [v4] at e4
  rcases k with _ | _ | k
  · rw [delay_zero, f] at e1; simp at e1
  · simp only [delay, show 1 ≤ 4 from by decide, if_true, f] at e4; simp at e4
  · simp only [delay, show ¬ (k + 1 + 1 ≤ 1) from by omega, if_false] at e1; simp at e1

end SFG
end DSP
