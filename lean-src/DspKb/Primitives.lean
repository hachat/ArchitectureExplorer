/-
  Part 1b: the three SFG / block-diagram primitives (Parhi §1.4.1–1.4.2), as systems on signals,
  and their basic properties, proved.

    unit delay   z⁻¹ : (z⁻¹x)(n) = x(n − 1)          (a register; Parhi draws it as  D  or  z⁻¹)
    multiplier   c·  : (c·x)(n)  = c · x(n)          (a constant-gain branch)
    adder        +   : (x + y)(n) = x(n) + y(n)      (a summing node)

  Definitions are generic; properties are proved for integer samples (`Int`: the fixed-point
  datapath of a hardware filter). No Mathlib, only Lean core lemmas and `omega`.
-/
import DspKb.Signal

namespace DSP

/-- A single-input single-output system maps an input signal to an output signal. -/
abbrev System (α : Type) := Signal α → Signal α

/-- The all-zero signal. -/
def zeroSig {α : Type} [Zero α] : Signal α := fun _ => 0

/-- Unit delay `z⁻¹`. -/
def unitDelay {α : Type} [Zero α] : System α := delay 1

/-- Constant multiplier with gain `c`. -/
def gain {α : Type} [Mul α] (c : α) : System α := fun x n => c * x n

/-- Two-input adder. -/
def adder {α : Type} [Add α] (x y : Signal α) : Signal α := fun n => x n + y n

/-! ### System properties (Parhi §1.2.1: LTI systems are exactly the convolution systems) -/

/-- Superposition: additivity and homogeneity. -/
def Linear {α : Type} [Add α] [Mul α] (S : System α) : Prop :=
  (∀ x y, S (adder x y) = adder (S x) (S y)) ∧ (∀ c x, S (gain c x) = gain c (S x))

/-- Time (shift) invariance: delaying the input delays the output by the same amount. -/
def TimeInvariant {α : Type} [Zero α] (S : System α) : Prop := ∀ d x, S (delay d x) = delay d (S x)

/-- Causality: the output at time n depends only on inputs at times ≤ n. -/
def Causal {α : Type} (S : System α) : Prop := ∀ x y n, (∀ m, m ≤ n → x m = y m) → S x n = S y n

/-- Linear time-invariant (LTI). -/
def LTI {α : Type} [Add α] [Mul α] [Zero α] (S : System α) : Prop := Linear S ∧ TimeInvariant S

/-! ### Delay -/

/-- Delays compose additively: z⁻ᵃ z⁻ᵇ = z⁻⁽ᵃ⁺ᵇ⁾. -/
theorem delay_delay {α : Type} [Zero α] (a b : Nat) (x : Signal α) :
    delay a (delay b x) = delay (a + b) x := by
  funext n
  simp only [delay]
  by_cases h1 : a ≤ n
  · by_cases h2 : b ≤ n - a
    · have h3 : a + b ≤ n := by omega
      have h4 : n - a - b = n - (a + b) := by omega
      simp [h1, h2, h3, h4]
    · have h3 : ¬ a + b ≤ n := by omega
      simp [h1, h2, h3]
  · have h3 : ¬ a + b ≤ n := by omega
    simp [h1, h3]

/-- `d` copies of a system in cascade. -/
def cascade {α : Type} (S : System α) : Nat → System α
  | 0 => id
  | d + 1 => fun x => cascade S d (S x)

/-- `d` unit delays in cascade are the delay z⁻ᵈ (a d-stage shift register). -/
theorem unitDelay_iterate {α : Type} [Zero α] (d : Nat) (x : Signal α) :
    cascade unitDelay d x = delay d x := by
  induction d generalizing x with
  | zero => simp [cascade]
  | succ d ih =>
    show cascade unitDelay d (unitDelay x) = delay (d + 1) x
    rw [ih]
    simp only [unitDelay]
    rw [delay_delay]

theorem delay_linear (d : Nat) : Linear (delay (α := Int) d) := by
  constructor
  · intro x y; funext n; simp only [delay, adder]; split <;> simp
  · intro c x; funext n; simp only [delay, gain]; split <;> simp

theorem delay_timeInvariant (d : Nat) : TimeInvariant (delay (α := Int) d) := by
  intro e x
  rw [delay_delay, delay_delay, Nat.add_comm]

theorem delay_causal (d : Nat) : Causal (delay (α := Int) d) := by
  intro x y n h
  simp only [delay]
  split
  · exact h _ (by omega)
  · rfl

theorem unitDelay_LTI : LTI (unitDelay (α := Int)) :=
  ⟨delay_linear 1, delay_timeInvariant 1⟩

/-! ### Multiplier -/

theorem gain_linear (c : Int) : Linear (gain c) := by
  constructor
  · intro x y; funext n; simp only [gain, adder]; exact Int.mul_add c (x n) (y n)
  · intro k x; funext n; simp only [gain]; exact Int.mul_left_comm c k (x n)

theorem gain_timeInvariant (c : Int) : TimeInvariant (gain c) := by
  intro d x; funext n; simp only [gain, delay]; split <;> simp

theorem gain_causal (c : Int) : Causal (gain c) := by
  intro x y n h; simp only [gain]; rw [h n (Nat.le_refl n)]

/-- Multipliers in cascade multiply their gains. -/
theorem gain_gain (a b : Int) (x : Signal Int) : gain a (gain b x) = gain (a * b) x := by
  funext n; simp only [gain]; exact (Int.mul_assoc a b (x n)).symm

/-- A delay and a multiplier commute (the basis of retiming a multiplier across a register). -/
theorem gain_delay_comm (c : Int) (d : Nat) (x : Signal Int) :
    gain c (delay d x) = delay d (gain c x) := gain_timeInvariant c d x

/-! ### Adder -/

theorem adder_comm (x y : Signal Int) : adder x y = adder y x := by
  funext n; exact Int.add_comm (x n) (y n)

theorem adder_assoc (x y z : Signal Int) : adder (adder x y) z = adder x (adder y z) := by
  funext n; exact Int.add_assoc (x n) (y n) (z n)

theorem adder_zero (x : Signal Int) : adder x zeroSig = x := by
  funext n; simp [adder, zeroSig]

/-- The adder is time invariant: delaying both inputs delays the sum. -/
theorem adder_delay (d : Nat) (x y : Signal Int) :
    adder (delay d x) (delay d y) = delay d (adder x y) := ((delay_linear d).1 x y).symm

/-- A multiplier distributes over an adder (sharing / un-sharing a multiplier). -/
theorem gain_adder (c : Int) (x y : Signal Int) : gain c (adder x y) = adder (gain c x) (gain c y) :=
  (gain_linear c).1 x y

/-! ### Building systems from primitives preserves the properties -/

theorem Linear.comp {S T : System Int} (hS : Linear S) (hT : Linear T) : Linear (S ∘ T) := by
  constructor
  · intro x y; simp only [Function.comp]; rw [hT.1, hS.1]
  · intro c x; simp only [Function.comp]; rw [hT.2, hS.2]

theorem TimeInvariant.comp {S T : System Int} (hS : TimeInvariant S) (hT : TimeInvariant T) :
    TimeInvariant (S ∘ T) := by
  intro d x; simp only [Function.comp]; rw [hT, hS]

theorem Causal.comp {S T : System Int} (hS : Causal S) (hT : Causal T) : Causal (S ∘ T) := by
  intro x y n h
  simp only [Function.comp]
  exact hS _ _ n (fun m hm => hT x y m (fun k hk => h k (Nat.le_trans hk hm)))

/-- Parallel connection through an adder: (S + T)(x) = S x + T x. -/
def parallel (S T : System Int) : System Int := fun x => adder (S x) (T x)

theorem Linear.parallel {S T : System Int} (hS : Linear S) (hT : Linear T) : Linear (parallel S T) := by
  constructor
  · intro x y; funext n; simp only [DSP.parallel, adder]; rw [hS.1, hT.1]; simp only [adder]; omega
  · intro c x; funext n; simp only [DSP.parallel, adder, gain]; rw [hS.2, hT.2]; simp only [gain]
    exact (Int.mul_add c _ _).symm

theorem TimeInvariant.parallel {S T : System Int} (hS : TimeInvariant S) (hT : TimeInvariant T) :
    TimeInvariant (parallel S T) := by
  intro d x; simp only [DSP.parallel]; rw [hS, hT, adder_delay]

theorem Causal.parallel {S T : System Int} (hS : Causal S) (hT : Causal T) : Causal (parallel S T) := by
  intro x y n h; simp only [DSP.parallel, adder]; rw [hS x y n h, hT x y n h]

end DSP
