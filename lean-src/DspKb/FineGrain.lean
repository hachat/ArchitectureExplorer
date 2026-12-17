/-
  Part 13: fine-grain pipelining. Parhi §3.2.2, printed p. 69 [pdf 86], Fig. 3.7 and Fig. 3.8.

  Book, p. 69: "Let T_M = 10 units and T_A = 2 units, and the desired clock period be (T_M + T_A)/2, i.e.,
  6 units. In this case the multiplier is broken into 2 smaller units with processing times of 6 units and
  4 units, respectively. Now by placing the latches on the horizontal cutset across the multiplier, the
  desired clock speed can be achieved. This is referred to as fine-grain pipelining."
  T_M and T_A (p. 64 [81]): "T_M is the time taken for multiplication and T_A is time needed for addition".

  Formalization. Fine-grain pipelining = (1) split an operator node v (function f, time T) into a chain
  v₁ → v₂ with f = f₂ ∘ f₁ and T = T₁ + T₂, then (2) pipeline on a feed-forward cutset that crosses the
  chain. Step (2) is `FnDFG.latchCut_response` (Cutset.lean). Here: Fig. 3.7 (data-broadcast FIR) and
  Fig. 3.8 (its fine-grain pipelined version), for every coefficient a, b, c, every split of each multiplier
  into two stages, and every input; timing with the book's numbers.
-/
import DspKb.Cutset

namespace DSP
namespace FnDFG

/-- Fig. 3.7: data-broadcast 3-tap FIR. Nodes: 0 = x, 1 = ×c, 2 = ×b, 3 = ×a, 4 = adder 1, 5 = adder 2
    (output). Edges: x → every multiplier; ×c → D → adder 1; ×b → adder 1; adder 1 → D → adder 2;
    ×a → adder 2. -/
def fig37 (a b c : Int) : FnDFG :=
  { numNodes := 6, input := 0, output := 5,
    edges := [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 4, 1⟩, ⟨2, 4, 0⟩, ⟨4, 5, 1⟩, ⟨3, 5, 0⟩],
    fn := fun v t => if v = 1 then c * t else if v = 2 then b * t else if v = 3 then a * t else t }

/-- Fig. 3.7 computes the FIR: y(n) = a·x(n) + b·x(n − 1) + c·x(n − 2), for every input. -/
theorem fig37_response (a b c : Int) (x : Signal Int) (n : Nat) :
    (fig37 a b c).response x n =
      a * x n + (if 1 ≤ n then b * x (n - 1) else 0) + (if 2 ≤ n then c * x (n - 2) else 0) := by
  simp only [response, fig37, eval, delay]
  by_cases h2 : 2 ≤ n
  · simp [h2, show 1 ≤ n by omega, show 1 ≤ n - 1 by omega, show n - 1 - 1 = n - 2 by omega]
    omega
  · by_cases h1 : 1 ≤ n
    · simp [h1, h2, show ¬ 1 ≤ n - 1 by omega]; omega
    · simp [h1, h2]

/-- The same filter with every multiplier split into two stages: ×c = q₁ ∘ p₁, ×b = q₂ ∘ p₂, ×a = q₃ ∘ p₃.
    Nodes: 0 = x, 1–3 = first stages m1 (for c, b, a), 4–6 = second stages m2, 7 = adder 1, 8 = adder 2. -/
def fig38Split (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int) : FnDFG :=
  { numNodes := 9, input := 0, output := 8,
    edges := [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 4, 0⟩, ⟨2, 5, 0⟩, ⟨3, 6, 0⟩,
              ⟨4, 7, 1⟩, ⟨5, 7, 0⟩, ⟨7, 8, 1⟩, ⟨6, 8, 0⟩],
    fn := fun v t => if v = 1 then p₁ t else if v = 2 then p₂ t else if v = 3 then p₃ t
      else if v = 4 then q₁ t else if v = 5 then q₂ t else if v = 6 then q₃ t else t }

section split
variable (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int) (x : Signal Int)

theorem split_edges : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).edges =
    [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 4, 0⟩, ⟨2, 5, 0⟩, ⟨3, 6, 0⟩,
     ⟨4, 7, 1⟩, ⟨5, 7, 0⟩, ⟨7, 8, 1⟩, ⟨6, 8, 0⟩] := rfl
theorem split_fn : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).fn = fun v t => if v = 1 then p₁ t else if v = 2 then p₂ t
    else if v = 3 then p₃ t else if v = 4 then q₁ t else if v = 5 then q₂ t else if v = 6 then q₃ t else t := rfl
theorem split_input : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).input = 0 := rfl

theorem split_e0 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 1) 0 = x := by
  funext n; simp [eval, split_input]

theorem split_e1 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 2) 1 = fun n => p₁ (x n) := by
  funext n; rw [eval_succ _ x _ 1 n (by simp [split_input])]; simp [split_edges, split_fn, split_e0]
theorem split_e2 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 2) 2 = fun n => p₂ (x n) := by
  funext n; rw [eval_succ _ x _ 2 n (by simp [split_input])]; simp [split_edges, split_fn, split_e0]
theorem split_e3 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 2) 3 = fun n => p₃ (x n) := by
  funext n; rw [eval_succ _ x _ 3 n (by simp [split_input])]; simp [split_edges, split_fn, split_e0]
theorem split_e4 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 3) 4 = fun n => q₁ (p₁ (x n)) := by
  funext n; rw [eval_succ _ x _ 4 n (by simp [split_input])]; simp [split_edges, split_fn, split_e1]
theorem split_e5 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 3) 5 = fun n => q₂ (p₂ (x n)) := by
  funext n; rw [eval_succ _ x _ 5 n (by simp [split_input])]; simp [split_edges, split_fn, split_e2]
theorem split_e6 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 3) 6 = fun n => q₃ (p₃ (x n)) := by
  funext n; rw [eval_succ _ x _ 6 n (by simp [split_input])]; simp [split_edges, split_fn, split_e3]
theorem split_e7 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 4) 7 =
    fun n => delay 1 (fun m => q₁ (p₁ (x m))) n + q₂ (p₂ (x n)) := by
  funext n; rw [eval_succ _ x _ 7 n (by simp [split_input])]
  simp [split_edges, split_fn, split_e4, split_e5]
theorem split_e8 (f : Nat) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (f + 5) 8 =
    fun n => delay 1 (fun m => delay 1 (fun k => q₁ (p₁ (x k))) m + q₂ (p₂ (x m))) n + q₃ (p₃ (x n)) := by
  funext n; rw [eval_succ _ x _ 8 n (by simp [split_input])]
  simp [split_edges, split_fn, split_e6, split_e7]

end split

/-- Splitting the multipliers does not change the function. -/
theorem fig38Split_response (a b c : Int) (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int)
    (h₁ : ∀ t, q₁ (p₁ t) = c * t) (h₂ : ∀ t, q₂ (p₂ t) = b * t) (h₃ : ∀ t, q₃ (p₃ t) = a * t)
    (x : Signal Int) : (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).response x = (fig37 a b c).response x := by
  funext n
  rw [fig37_response]
  show (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).eval x (4 + 5) 8 n = _
  rw [split_e8]
  simp only [h₁, h₂, h₃, delay]
  by_cases h2 : 2 ≤ n
  · simp [h2, show 1 ≤ n by omega, show 1 ≤ n - 1 by omega, show n - 1 - 1 = n - 2 by omega]
    omega
  · by_cases h1 : 1 ≤ n
    · simp [h1, h2, show ¬ 1 ≤ n - 1 by omega]; omega
    · simp [h1, h2]

/-- The horizontal cutset across the multipliers (dashed line of Fig. 3.8): S = {x, the three m1 stages}. -/
def fineCut : Nat → Bool := fun v => v == 0 || v == 1 || v == 2 || v == 3

/-- Fig. 3.8: latches on the three m1 → m2 edges. -/
def fig38 (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int) : FnDFG := (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).latchCut fineCut

theorem fineCut_feedForward (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int) :
    (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).FeedForward fineCut := by
  simp only [FeedForward, fig38Split]; decide

/-- **Fig. 3.8 is correct** (p. 69): for every a, b, c, every split of each multiplier into two stages
    (second stages map 0 to 0), and every input, the fine-grain pipelined filter outputs the FIR output
    one sample later: y(n − 1) = a·x(n − 1) + b·x(n − 2) + c·x(n − 3). -/
theorem fig38_response (a b c : Int) (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int)
    (h₁ : ∀ t, q₁ (p₁ t) = c * t) (h₂ : ∀ t, q₂ (p₂ t) = b * t) (h₃ : ∀ t, q₃ (p₃ t) = a * t)
    (z₁ : q₁ 0 = 0) (z₂ : q₂ 0 = 0) (z₃ : q₃ 0 = 0) (x : Signal Int) :
    (fig38 p₁ p₂ p₃ q₁ q₂ q₃).response x = delay 1 ((fig37 a b c).response x) := by
  have h0 : ∀ v, fineCut v = false → (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).fn v 0 = 0 := by
    intro v hv
    rw [split_fn]
    by_cases e1 : v = 1
    · simp [fineCut, e1] at hv
    by_cases e2 : v = 2
    · simp [fineCut, e2] at hv
    by_cases e3 : v = 3
    · simp [fineCut, e3] at hv
    simp only [e1, e2, e3, if_false]
    by_cases e4 : v = 4
    · simp [e4, z₁]
    by_cases e5 : v = 5
    · simp [e5, z₂]
    by_cases e6 : v = 6
    · simp [e6, z₃]
    simp [e4, e5, e6]
  rw [fig38, latchCut_response _ _ (fineCut_feedForward p₁ p₂ p₃ q₁ q₂ q₃) rfl rfl h0 x,
    fig38Split_response a b c _ _ _ _ _ _ h₁ h₂ h₃]

/-- An honest split exists for any coefficient: the first stage computes the product, the second passes
    it on (the book does not say how the multiplier is split internally, only the 6 + 4 u.t. timing). -/
theorem fig38_response_example (a b c : Int) (x : Signal Int) :
    (fig38 (c * ·) (b * ·) (a * ·) id id id).response x = delay 1 ((fig37 a b c).response x) :=
  fig38_response a b c (c * ·) (b * ·) (a * ·) id id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl x

end FnDFG

namespace DFG

/-- Fig. 3.7 timing with T_M = 10, T_A = 2: critical path T_M + T_A = 12 (×b → adder 1). -/
theorem fig37_cp : (ofList [0, 10, 10, 10, 2, 2] (FnDFG.fig37 1 1 1).edges).CriticalPath 12 :=
  criticalPath_ofList _ [0, 10, 10, 10, 12, 12] _ 12 [2, 4] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨2, 4, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)

/-- The split multiplier without latches: m1 (6) → m2 (4) → adder (2) gives 12 again. Splitting alone
    does not help. -/
theorem fig38Split_cp : (ofList [0, 6, 6, 6, 4, 4, 4, 2, 2] (FnDFG.fig38Split id id id id id id).edges).CriticalPath 12 :=
  criticalPath_ofList _ [0, 6, 6, 6, 10, 10, 10, 12, 12] _ 12 [2, 5, 7] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨2, 5, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨5, 7, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)

/-- **Fig. 3.8**: with latches on the horizontal cutset the critical path is 6 = (T_M + T_A)/2 u.t. -/
theorem fig38_cp : (ofList [0, 6, 6, 6, 4, 4, 4, 2, 2] (FnDFG.fig38 id id id id id id).edges).CriticalPath 6 :=
  criticalPath_ofList _ [0, 6, 6, 6, 4, 4, 4, 6, 6] _ 6 [1] rfl (by decide) (by decide) (by decide) trivial (by decide)

/-- So the sample period halves: Fig. 3.7 supports T_sample ≥ 12, Fig. 3.8 supports T_sample ≥ 6. -/
theorem fig38_samplePeriod (Ts : Nat) :
    (ofList [0, 6, 6, 6, 4, 4, 4, 2, 2] (FnDFG.fig38 id id id id id id).edges).SupportsSamplePeriod 1 Ts ↔ 6 ≤ Ts := by
  rw [supportsSamplePeriod_iff fig38_cp, Nat.one_mul]

end DFG
end DSP
