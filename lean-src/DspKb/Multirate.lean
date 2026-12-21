/-
  Part 5: linearity vs. sampling rate, the four classes of DSP systems.

  Parhi §1.4.3 (printed p. 37): "DFGs, as well as block diagrams, can be used to describe both linear
  single-rate and nonlinear multirate DSP systems", while SFGs are only for linear single-rate
  networks (§1.4.2, p. 35). Linearity and rate are independent properties, so all four combinations
  exist. Each one is exhibited and proved here:

    linear    single-rate : the FIR filter (FIR.lean, `firSpec_LTI`), any gain or delay
    linear    multirate   : decimator (1.52) and expander (1.53), §1.2.9 p. 22–23
    nonlinear single-rate : squarer x(n)², compare–select max(x(n), x(n−1)) (Viterbi ACS, §1.2.8)
    nonlinear multirate   : squarer followed by a decimator

  Note on the book (p. 23): it says "Decimation and interpolation are nonlinear operations". In the
  usual sense (superposition) they are LINEAR, proved below; what they are not is time-invariant
  (shift-invariant), also proved below. The book's remark is best read as "not LTI".
-/
import DspKb.Primitives

namespace DSP

/-! ### Multirate building blocks (§1.2.9) -/

/-- M-fold decimator (downsampler), eq. (1.52): y(n) = x(Mn). -/
def decimate (M : Nat) : System Int := fun x n => x (M * n)

/-- L-fold expander (upsampler), eq. (1.53): y(n) = x(n/L) if L divides n, else 0. -/
def expand (L : Nat) : System Int := fun x n => if n % L = 0 then x (n / L) else 0

theorem decimate_linear (M : Nat) : Linear (decimate M) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem expand_linear (L : Nat) : Linear (expand L) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> funext n <;>
    by_cases h : n % L = 0 <;> simp [expand, adder, gain, h]

/-- The 2-fold decimator is not time-invariant: delaying the input by one sample does not delay
    the output by one sample. Counterexample: the unit impulse. -/
theorem decimate_not_timeInvariant : ¬ TimeInvariant (decimate 2) := by
  intro h
  have := congrFun (h 1 impulse) 1
  simp [decimate, delay, impulse] at this

/-- Noble identity (Fig. 1.14, p. 23): M·d delays before an M-fold decimator equal d delays after it.
    So the decimator is periodically time-invariant with period M. -/
theorem decimate_delay (M d : Nat) (hM : 0 < M) (x : Signal Int) :
    decimate M (delay (M * d) x) = delay d (decimate M x) := by
  funext n
  simp only [decimate, delay]
  by_cases h : d ≤ n
  · rw [if_pos (Nat.mul_le_mul_left M h), if_pos h, Nat.mul_sub]
  · rw [if_neg (fun h' => h (Nat.le_of_mul_le_mul_left h' hM)), if_neg h]

/-! ### Nonlinear single-rate systems -/

/-- Squarer y(n) = x(n)². -/
def square : System Int := fun x n => x n * x n

/-- Compare–select y(n) = max(x(n), x(n − 1)), the core of the Viterbi add-compare-select (§1.2.8). -/
def compareSelect : System Int := fun x n => max (x n) (delay 1 x n)

theorem square_not_linear : ¬ Linear square := by
  intro h
  have := congrFun (h.2 2 impulse) 0
  simp [square, gain, impulse] at this

theorem square_timeInvariant : TimeInvariant square := by
  intro d x; funext n; by_cases h : d ≤ n <;> simp [square, delay, h]

theorem square_causal : Causal square := by
  intro x y n hxy; simp [square, hxy n (Nat.le_refl n)]

theorem compareSelect_not_linear : ¬ Linear compareSelect := by
  intro h
  have := congrFun (h.1 impulse (gain (-1) impulse)) 0
  simp [compareSelect, adder, gain, impulse, delay] at this
  exact absurd this (by decide)

theorem compareSelect_timeInvariant : TimeInvariant compareSelect := by
  intro d x; funext n
  simp only [compareSelect, delay]
  by_cases h : d ≤ n <;> by_cases h1 : 1 ≤ n <;> by_cases h2 : d ≤ n - 1 <;> by_cases h3 : 1 ≤ n - d <;>
    simp [h, h1, h2, h3, show n - 1 - d = n - d - 1 by omega] <;> omega

/-! ### Nonlinear multirate system -/

/-- A squarer followed by a 2-fold decimator: neither linear nor time-invariant. -/
def squareDecimate : System Int := decimate 2 ∘ square

theorem squareDecimate_not_linear : ¬ Linear squareDecimate := by
  intro h
  have := congrFun (h.2 2 impulse) 0
  simp [squareDecimate, decimate, square, gain, impulse] at this

theorem squareDecimate_not_timeInvariant : ¬ TimeInvariant squareDecimate := by
  intro h
  have := congrFun (h 1 impulse) 1
  simp [squareDecimate, decimate, square, delay, impulse] at this

/-! ### Summary: the four classes are all inhabited (linear × time-invariant as the rate witness) -/

theorem four_classes :
    (Linear (gain (3 : Int)) ∧ TimeInvariant (gain (3 : Int))) ∧
    (Linear (decimate 2) ∧ ¬ TimeInvariant (decimate 2)) ∧
    (¬ Linear square ∧ TimeInvariant square) ∧
    (¬ Linear squareDecimate ∧ ¬ TimeInvariant squareDecimate) :=
  ⟨⟨gain_linear 3, gain_timeInvariant 3⟩, ⟨decimate_linear 2, decimate_not_timeInvariant⟩,
   ⟨square_not_linear, square_timeInvariant⟩, ⟨squareDecimate_not_linear, squareDecimate_not_timeInvariant⟩⟩

end DSP
