/-
  DSP knowledge base: Lean 4 formalization
  Part 1: discrete-time signals and the delay operator z⁻ᵈ.
  Reference: K.K. Parhi, VLSI Digital Signal Processing Systems (Wiley, 1999), §1.2–1.4.
  No Mathlib dependency: only Lean core type classes (Add, Mul, Zero).
-/
namespace DSP

/-- A discrete-time signal `x(n)`, `n = 0, 1, 2, …`.
    Samples before time 0 are taken as zero (causal signals, zero initial state). -/
abbrev Signal (α : Type) := Nat → α

/-- The delay operator `z⁻ᵈ`: `(z⁻ᵈ x)(n) = x(n − d)` for `n ≥ d`, and `0` before that. -/
def delay {α : Type} [Zero α] (d : Nat) (x : Signal α) : Signal α :=
  fun n => if d ≤ n then x (n - d) else 0

/-- The unit impulse `δ(n)`. -/
def impulse {α : Type} [Zero α] [OfNat α 1] : Signal α :=
  fun n => if n = 0 then 1 else 0

/-- First `len` samples of a signal, for evaluation and testing. -/
def Signal.take {α : Type} (x : Signal α) (len : Nat) : List α :=
  (List.range len).map x

@[simp] theorem delay_zero {α : Type} [Zero α] (x : Signal α) : delay 0 x = x := by
  funext n; simp [delay]

end DSP
