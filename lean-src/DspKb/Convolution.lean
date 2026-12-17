/-
  Part 2: convolution, the general description of an LTI system (Parhi §1.2.1, eq. 1.1).

      y(n) = x(n) ∗ h(n) = Σ_k x(k) h(n − k)

  For causal signals (zero before n = 0, the only kind that can be built, Parhi §1.2.1) the sum
  runs over k = 0 … n. We use the equivalent form Σ_{k=0}^{n} h(k) x(n − k).
  Proved here: convolution is linear, time invariant and causal, and the system is
  characterised by its unit-sample response (h ∗ δ = h).
-/
import DspKb.Primitives

namespace DSP

/-- Σ_{k < L} f(k). -/
def sumTo (L : Nat) (f : Nat → Int) : Int := ((List.range L).map f).sum

/-- Causal convolution: `conv h x n = Σ_{k=0}^{n} h(k) · x(n − k)`. -/
def conv (h : Signal Int) : System Int := fun x n => sumTo (n + 1) (fun k => h k * x (n - k))

/-! ### Finite-sum lemmas (core Lean only) -/

theorem sumTo_zero (f : Nat → Int) : sumTo 0 f = 0 := rfl

theorem sumTo_succ (L : Nat) (f : Nat → Int) : sumTo (L + 1) f = sumTo L f + f L := by
  simp [sumTo, List.range_succ, List.sum_append]

theorem sumTo_add (L : Nat) (f g : Nat → Int) : sumTo L (fun k => f k + g k) = sumTo L f + sumTo L g := by
  induction L with
  | zero => rfl
  | succ L ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_mul (L : Nat) (c : Int) (f : Nat → Int) : sumTo L (fun k => c * f k) = c * sumTo L f := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo_succ, sumTo_succ, ih, Int.mul_add]

theorem sumTo_congr (L : Nat) (f g : Nat → Int) (h : ∀ k, k < L → f k = g k) : sumTo L f = sumTo L g := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun k hk => h k (by omega)), h L (by omega)]

/-- Extending a sum by terms that are zero does not change it. -/
theorem sumTo_extend (L₁ L₂ : Nat) (f : Nat → Int) (hle : L₁ ≤ L₂)
    (hz : ∀ k, L₁ ≤ k → k < L₂ → f k = 0) : sumTo L₂ f = sumTo L₁ f := by
  induction L₂ with
  | zero => have : L₁ = 0 := by omega
            subst this; rfl
  | succ L ih =>
    by_cases h : L₁ ≤ L
    · rw [sumTo_succ, ih h (fun k h1 h2 => hz k h1 (by omega)), hz L h (by omega)]; omega
    · have : L₁ = L + 1 := by omega
      subst this; rfl

/-! ### Convolution is LTI and causal -/

theorem conv_linear (h : Signal Int) : Linear (conv h) := by
  constructor
  · intro x y; funext n; simp only [conv, adder]
    rw [← sumTo_add]; apply sumTo_congr; intro k _; exact Int.mul_add _ _ _
  · intro c x; funext n; simp only [conv, gain]
    rw [← sumTo_mul]; apply sumTo_congr; intro k _; exact Int.mul_left_comm _ _ _

theorem conv_unitDelay (h x : Signal Int) : conv h (delay 1 x) = delay 1 (conv h x) := by
  funext n
  cases n with
  | zero => simp [conv, delay, sumTo]
  | succ n =>
    simp only [conv]
    rw [sumTo_succ]
    have hlast : h (n + 1) * delay 1 x (n + 1 - (n + 1)) = 0 := by simp [delay]
    rw [hlast, Int.add_zero]
    simp only [delay, show 1 ≤ n + 1 from by omega, if_true, show n + 1 - 1 = n from by omega]
    apply sumTo_congr; intro k hk
    have h1 : 1 ≤ n + 1 - k := by omega
    have h2 : n + 1 - k - 1 = n - k := by omega
    simp [h1, h2]

theorem conv_timeInvariant (h : Signal Int) : TimeInvariant (conv h) := by
  intro d x
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 = 1 + d from Nat.add_comm d 1, ← delay_delay, conv_unitDelay, ih, delay_delay]

theorem conv_causal (h : Signal Int) : Causal (conv h) := by
  intro x y n hxy; simp only [conv]
  apply sumTo_congr; intro k _; rw [hxy (n - k) (by omega)]

theorem conv_LTI (h : Signal Int) : LTI (conv h) := ⟨conv_linear h, conv_timeInvariant h⟩

/-- The unit-sample response of the convolution system with kernel `h` is `h` itself
    (Parhi: an LTI system is completely characterised by its unit-sample response). -/
theorem conv_impulse (h : Signal Int) : conv h impulse = h := by
  funext n
  simp only [conv]
  rw [sumTo_succ]
  have : sumTo n (fun k => h k * impulse (n - k)) = 0 := by
    have hz : sumTo n (fun k => h k * impulse (n - k)) = sumTo n (fun _ => 0) :=
      sumTo_congr n _ _ (fun k hk => by simp [impulse, show n - k ≠ 0 from by omega])
    rw [hz]; clear hz
    induction n with
    | zero => rfl
    | succ n ih => rw [sumTo_succ, ih]; rfl
  rw [this]; simp [impulse]

/-! ### FIR and IIR (Parhi §1.2.1, §1.2.3) -/

/-- `h` has finite duration `M`: h(k) = 0 for k ≥ M. Convolution with such an `h` is an FIR system;
    otherwise it is IIR. -/
def FiniteDuration (h : Signal Int) (M : Nat) : Prop := ∀ k, M ≤ k → h k = 0

/-- The unit-sample response of an M-tap FIR filter with coefficients b = [b(0), …, b(M−1)]. -/
def coeffs (b : List Int) : Signal Int := fun k => b.getD k 0

theorem coeffs_finite (b : List Int) : FiniteDuration (coeffs b) b.length := by
  intro k hk; simp [coeffs, List.getD, List.getElem?_eq_none (by omega : b.length ≤ k)]

end DSP
