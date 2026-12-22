/-
  Part 34: look-ahead PIPELINING of recursive filters (Parhi §10.2–10.4, printed p. 316–335 [329–348]).

  A recursive filter is D(z)·Y(z) = N(z)·U(z) with D(0) = 1. Look-ahead multiplies both sides by the same P(z) with
  P(0) = 1, so that P·D has no terms z⁻¹ … z^{−(M−1)}: the feedback loop then holds M delays, which can be moved into
  the loop's multiplier and adder (retiming). Everything is over an arbitrary commutative ring R.

  * `lookahead_iff`: any P with P(0) = 1 keeps the filter: exactly the same output for every input.
  * `clusterP_clears`: the clustered choice (10.30), P = the first M terms of 1/D, clears z⁻¹ … z^{−(M−1)}, any order.
  * `scatter2_clears`: P(z) = D(−z) (10.45) leaves only even powers of z⁻¹, any order.
  * `scatter2_up`: the same step on D(z^m), so log₂ M steps give a denominator in z^{−M} (power-of-2 decomposition, §10.4.4).

  Stability is not covered here: scattered look-ahead keeps every pole radius, clustered look-ahead may add unstable
  poles (Example 10.4.2). The Explorer checks that numerically for the coefficients in use.
-/
import DspKb.RingSeries

namespace DSP
namespace LookAheadPipe

open Lean.Grind (CommRing)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [CommRing R]

/-- A series with constant term 1 can be cancelled. -/
theorem cancel (P f : Ser R) (h0 : P.c 0 = 1) (h : ∀ k, (P * f).c k = 0) : ∀ k, f.c k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have := h k
    rw [Ser.mul_c, gsum_succ_front, h0, gsum_eq_zero k _ (fun i hi => by
      rw [ih (k - (i + 1)) (by omega)]; grind)] at this
    simp only [Nat.sub_zero] at this
    grind

/-- **Look-ahead keeps the filter**: multiplying numerator and denominator by the same P, P(0) = 1, changes no output. -/
theorem lookahead_iff (D N P u y : Ser R) (h0 : P.c 0 = 1) : D * y = N * u ↔ (P * D) * y = (P * N) * u := by
  constructor
  · intro h
    have e1 : (P * D) * y = P * (D * y) := by grind
    have e2 : (P * N) * u = P * (N * u) := by grind
    rw [e1, e2, h]
  · intro h
    have hz : P * (D * y - N * u) = 0 := by grind
    have := cancel P (D * y - N * u) h0 (fun k => by rw [hz, Ser.zero_c])
    ext k
    have := this k
    rw [Ser.sub_c] at this
    grind

/-- r_0 = 1, r_i = Σ_{k ≥ 1} a_k·r_{i−k} (10.30), with a_k = −D(k): the first terms of 1/D. -/
def r (d : Nat → R) : Nat → R
  | 0 => 1
  | j + 1 => - gsum (j + 1) (fun i => if _h : i < j + 1 then r d i * d (j + 1 - i) else 0)
termination_by j => j

/-- The clustered look-ahead polynomial: the first M terms of 1/D. -/
def clusterP (D : Ser R) (M : Nat) : Ser R := ⟨fun k => if k < M then r D.c k else 0⟩

theorem clusterP_zero (D : Ser R) (M : Nat) (hM : 0 < M) : (clusterP D M).c 0 = 1 := by
  show (if 0 < M then r D.c 0 else 0) = 1
  rw [if_pos hM, r]

/-- **Clustered look-ahead**: P·D has no terms z⁻¹ … z^{−(M−1)}, for a denominator of any order. -/
theorem clusterP_clears (D : Ser R) (hD : D.c 0 = 1) (M j : Nat) (hj : 0 < j) (hM : j < M) :
    (clusterP D M * D).c j = 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Ser.mul_c, gsum_congr (j + 1 + 1) _ (fun i => r D.c i * D.c (j + 1 - i)) (fun i hi => by
    show (if i < M then r D.c i else 0) * _ = _; rw [if_pos (by omega)])]
  rw [gsum_succ, Nat.sub_self, hD]
  conv => lhs; rhs; rw [r]
  rw [gsum_congr (j + 1) (fun i => if h : i < j + 1 then r D.c i * D.c (j + 1 - i) else 0)
    (fun i => r D.c i * D.c (j + 1 - i)) (fun i hi => dif_pos hi)]
  grind

/-- D(−z): every odd coefficient changes sign. -/
def neg (D : Ser R) : Ser R := ⟨fun k => if k % 2 = 0 then D.c k else - D.c k⟩

theorem neg_zero (D : Ser R) (hD : D.c 0 = 1) : (neg D).c 0 = 1 := hD

/-- **Scattered look-ahead, one doubling** (10.45): D(−z)·D(z) has only even powers of z⁻¹, any order. -/
theorem scatter2_clears (D : Ser R) (j : Nat) (hj : j % 2 = 1) : (neg D * D).c j = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, j + 1 = 2 * n := ⟨(j + 1) / 2, by omega⟩
  rw [Ser.mul_c, hn, gsum_mirror]
  apply gsum_eq_zero
  intro i hi
  show (if i % 2 = 0 then D.c i else - D.c i) * D.c (j - i)
    + (if (2 * n - 1 - i) % 2 = 0 then D.c (2 * n - 1 - i) else - D.c (2 * n - 1 - i)) * D.c (j - (2 * n - 1 - i)) = 0
  rw [show 2 * n - 1 - i = j - i by omega, show j - (j - i) = i by omega]
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_neg (by omega)]; grind
  · rw [if_neg h, if_pos (by omega)]; grind

/-- E(z^m): the coefficients of E, m samples apart. -/
def up (m : Nat) (E : Ser R) : Ser R := ⟨fun k => if k % m = 0 then E.c (k / m) else 0⟩

theorem up_zero (m : Nat) (E : Ser R) : (up m E).c 0 = E.c 0 := by
  show (if 0 % m = 0 then E.c (0 / m) else 0) = _
  rw [Nat.zero_mod, if_pos rfl, Nat.zero_div]

/-- Spreading is multiplicative. -/
theorem up_mul (m : Nat) (hm : 0 < m) (E F : Ser R) : up m E * up m F = up m (E * F) := by
  ext k
  show gsum (k + 1) (fun i => (if i % m = 0 then E.c (i / m) else 0) * (if (k - i) % m = 0 then F.c ((k - i) / m) else 0))
    = if k % m = 0 then gsum (k / m + 1) (fun i => E.c i * F.c (k / m - i)) else 0
  by_cases hk : k % m = 0
  · rw [if_pos hk]
    obtain ⟨q, rfl⟩ : ∃ q, k = m * q := ⟨k / m, by have := Nat.div_add_mod k m; omega⟩
    rw [Nat.mul_div_cancel_left q hm]
    have hs : m * (q + 1) = m * q + m := Nat.mul_succ m q
    rw [← gsum_extend (m * q + 1) (m * (q + 1)) (fun i => (if i % m = 0 then E.c (i / m) else 0) *
      (if i ≤ m * q then (if (m * q - i) % m = 0 then F.c ((m * q - i) / m) else 0) else 0)) (by omega)
      (fun i h1 _ => by show _ * (if i ≤ m * q then _ else _) = 0; rw [if_neg (c := i ≤ m * q) (by omega)]; grind) |>.trans (gsum_congr _ _ _ (fun i hi => by
        rw [if_pos (c := i ≤ m * q) (by omega)]))]
    rw [gsum_block, gsum_single m 0 _ hm (fun i hi h0 => gsum_eq_zero _ _ (fun t _ => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, if_neg h0]; grind))]
    apply gsum_congr; intro t ht
    have h1 : m * t ≤ m * q := Nat.mul_le_mul_left m (by omega)
    rw [Nat.add_zero, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left t hm, if_pos h1, ← Nat.mul_sub,
      Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hm]
  · rw [if_neg hk]
    apply gsum_eq_zero; intro i hi
    by_cases h1 : i % m = 0
    · have : (k - i) % m ≠ 0 := by
        intro h2
        apply hk
        rw [show k = i + (k - i) by omega, Nat.add_mod, h1, h2]; simp
      rw [if_neg this]; grind
    · rw [if_neg h1]; grind

/-- **Scattered look-ahead, every further doubling** (§10.4.4): on a denominator D(z^m) the factor D(−z^m) leaves only
    powers of z^{−2m}; with m = 1, 2, 4, … the loop holds M = 2m delays after each step. -/
theorem scatter2_up (m : Nat) (hm : 0 < m) (D : Ser R) (j : Nat) (hj : j % (2 * m) ≠ 0) :
    (up m (neg D) * up m D).c j = 0 := by
  rw [up_mul m hm]
  show (if j % m = 0 then (neg D * D).c (j / m) else 0) = 0
  split
  · rename_i h
    apply scatter2_clears
    have h1 := Nat.mod_mul (x := j) (a := m) (b := 2)
    rw [Nat.mul_comm m 2, h] at h1
    rcases Nat.mod_two_eq_zero_or_one (j / m) with h2 | h2
    · rw [h2] at h1; simp at h1; omega
    · exact h2
  · rfl

/-- Example 10.4.1 (10.28): D = 1 − 5/4 z⁻¹ + 3/8 z⁻², scaled to whole numbers of w = z⁻¹/8 (D = 1 − 10w + 24w²):
    the 2-stage clustered P is 1 + 10w and P·D = 1 − 76w² + 240w³ (= 1 − 19/16 z⁻² + 15/32 z⁻³). -/
example : let D : Ser Int := ⟨fun k => [1, -10, 24].getD k 0⟩
    (List.range 4).map (clusterP D 2).c = [1, 10, 0, 0] ∧
    (List.range 5).map (clusterP D 2 * D).c = [1, 0, -76, 240, 0] := by decide +kernel

end LookAheadPipe
end DSP
