/-
  Part 21: the power reduction factor β (§3.4, printed p. 75–79 [92–96]), defined and derived.

  Both low-power derivations reduce to one quadratic in β with a speed-up factor a:
      betaPoly a V₀ V_t β := a·(βV₀ − V_t)² − β·(V₀ − V_t)²,
  with a = M for M-level pipelining (eq. 3.15, from `eq315`) and a = L for L-parallel processing (eq. 3.23, from
  `eq323`). The power reduction factor is β² (P′/P = β², eqs. 3.12, 3.24).

  * `PowerFactor a V₀ V_t β`: β is the feasible root (betaPoly = 0 and βV₀ > V_t, so the circuit still switches).
  * `betaPoly_at_threshold`, `betaPoly_at_one`: the sign change, betaPoly < 0 at β = V_t/V₀ and > 0 at β = 1
    when a > 1, so a real root lies in between.
  * `powerFactor_unique`: at most one feasible root (the two roots multiply to (V_t/V₀)², so only one exceeds V_t/V₀).
  * `powerFactor_lt_one`: a > 1 ⇒ β < 1, so the supply really drops and the power really falls (β² < 1).
  * `betaPoly_sign`: past V_t/V₀, betaPoly x ≤ 0 iff x ≤ β; so the root can be found by bisection.
  * `bisect`: the bisection intervals, with `bisect_invariant` (betaPoly(lo) ≤ 0 < betaPoly(hi)) and `bisect_width`
    ((1 − V_t/V₀)/2ⁿ). The roots are irrational in the book's examples, so in `Rat` β is pinned by these intervals.
  * `pipelining_factor`, `parallel_factor`: the timing condition from the delay model is exactly `betaPoly = 0`,
    and the power ratio is β².
-/
import DspKb.Power

namespace DSP.LowPower

/-- The β-quadratic: a(βV₀ − V_t)² − β(V₀ − V_t)². a = M (pipelining) or L (parallel). -/
def betaPoly (a V Vt β : Rat) : Rat := a * (β * V - Vt) ^ 2 - β * (V - Vt) ^ 2

/-- β is the supply scaling factor: the feasible root (the scaled supply stays above threshold). -/
def PowerFactor (a V Vt β : Rat) : Prop := betaPoly a V Vt β = 0 ∧ β * V > Vt

/-- The power reduction factor P′/P. -/
def powerReduction (β : Rat) : Rat := β ^ 2

/-- At β = V_t/V₀ (supply at threshold) the quadratic is negative. -/
theorem betaPoly_at_threshold (a V Vt : Rat) (hV : 0 < V) (hVt : 0 < Vt) (hd : Vt < V) :
    betaPoly a V Vt (Vt / V) < 0 := by
  simp only [betaPoly]
  have e : Vt / V * V = Vt := Rat.div_mul_cancel (by grind)
  rw [e]
  have p : 0 < Vt / V := by
    by_cases hp : 0 < Vt / V
    · exact hp
    · exfalso
      have := Rat.mul_le_mul_of_nonneg_right (show Vt / V ≤ 0 by grind) (Rat.le_of_lt hV)
      grind
  have q : 0 < (V - Vt) ^ 2 := by have := Rat.mul_pos (show 0 < V - Vt by grind) (show 0 < V - Vt by grind); grind
  have r := Rat.mul_pos p q
  grind

/-- At β = 1 (no scaling) it is (a − 1)(V₀ − V_t)² > 0 when a > 1. -/
theorem betaPoly_at_one (a V Vt : Rat) (ha : 1 < a) (hd : Vt < V) : 0 < betaPoly a V Vt 1 := by
  simp only [betaPoly]
  have q : 0 < (V - Vt) * (V - Vt) := Rat.mul_pos (by grind) (by grind)
  have r := Rat.mul_pos (show 0 < a - 1 by grind) q
  grind

/-- **Uniqueness**: at most one feasible root. -/
theorem powerFactor_unique (a V Vt x y : Rat) (ha : 0 < a) (_hV : 0 < V) (hVt : 0 ≤ Vt)
    (hx : PowerFactor a V Vt x) (hy : PowerFactor a V Vt y) : x = y := by
  obtain ⟨hx0, hxV⟩ := hx
  obtain ⟨hy0, hyV⟩ := hy
  simp only [betaPoly] at hx0 hy0
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    -- subtracting: (x − y)(a V²(x + y) − 2aVV_t − (V − V_t)²) = 0, so aV²(x + y) = 2aVV_t + (V − V_t)²
    have d : (x - y) * (a * V ^ 2 * (x + y) - 2 * a * V * Vt - (V - Vt) ^ 2) = 0 := by grind
    have hne : x - y ≠ 0 := by grind
    have s : a * V ^ 2 * (x + y) = 2 * a * V * Vt + (V - Vt) ^ 2 := by
      rcases Rat.mul_eq_zero.1 d with h | h
      · exact absurd h hne
      · grind
    -- then Vieta: a V² x y = a V_t², i.e. (xV)(yV) = V_t²
    have pr : a * ((x * V) * (y * V) - Vt * Vt) = 0 := by grind
    have pr' : (x * V) * (y * V) = Vt * Vt := by
      rcases Rat.mul_eq_zero.1 pr with h | h
      · grind
      · grind
    -- but xV > V_t ≥ 0 and yV > V_t ≥ 0 force (xV)(yV) > V_t²
    have m1 : Vt * Vt ≤ Vt * (y * V) := Rat.mul_le_mul_of_nonneg_left (by grind) hVt
    have m2 : Vt * (y * V) < (x * V) * (y * V) := Rat.mul_lt_mul_of_pos_right hxV (by grind)
    grind

/-- **β < 1** whenever the speed-up a exceeds 1: the supply is really lowered. -/
theorem powerFactor_lt_one (a V Vt β : Rat) (ha : 1 < a) (hVt : 0 ≤ Vt) (hd : Vt < V)
    (h : PowerFactor a V Vt β) : β < 1 := by
  obtain ⟨h0, hβV⟩ := h
  simp only [betaPoly] at h0
  by_cases hb : β < 1
  · exact hb
  · exfalso
    have hb1 : 1 ≤ β := by grind
    -- u := βV₀ − V_t ≥ β(V₀ − V_t) =: βd > 0
    have hu : β * (V - Vt) ≤ β * V - Vt := by
      have := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ β from hb1) hVt; grind
    have hd0 : 0 < β * (V - Vt) := Rat.mul_pos (by grind) (by grind)
    have sq1 := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hd0)
    have sq2 := Rat.mul_le_mul_of_nonneg_right hu (show 0 ≤ β * V - Vt by grind)
    have sq : (β * (V - Vt)) * (β * (V - Vt)) ≤ (β * V - Vt) * (β * V - Vt) := by grind
    have pos : 0 < (a * β - 1) * (β * ((V - Vt) * (V - Vt))) :=
      Rat.mul_pos (by have := Rat.mul_le_mul_of_nonneg_left hb1 (show 0 ≤ a by grind); grind)
        (Rat.mul_pos (by grind) (Rat.mul_pos (by grind) (by grind)))
    have aq : a * ((β * (V - Vt)) * (β * (V - Vt))) ≤ a * ((β * V - Vt) * (β * V - Vt)) :=
      Rat.mul_le_mul_of_nonneg_left sq (by grind)
    grind

/-- 0 < β: a feasible root is positive (V_t ≥ 0, V₀ > 0). -/
theorem powerFactor_pos (a V Vt β : Rat) (hV : 0 < V) (hVt : 0 ≤ Vt) (h : PowerFactor a V Vt β) : 0 < β := by
  obtain ⟨_, hβV⟩ := h
  by_cases hb : 0 < β
  · exact hb
  · exfalso
    have := Rat.mul_le_mul_of_nonneg_right (show β ≤ 0 by grind) (Rat.le_of_lt hV)
    grind

/-- So the power reduction factor β² is strictly between 0 and 1. -/
theorem powerReduction_bounds (a V Vt β : Rat) (ha : 1 < a) (hV : 0 < V) (hVt : 0 ≤ Vt) (hd : Vt < V)
    (h : PowerFactor a V Vt β) : 0 < powerReduction β ∧ powerReduction β < 1 := by
  have p := powerFactor_pos a V Vt β hV hVt h
  have l := powerFactor_lt_one a V Vt β ha hVt hd h
  simp only [powerReduction]
  have m := Rat.mul_lt_mul_of_pos_left l p
  constructor
  · have := Rat.mul_pos p p; grind
  · grind

/-- **Sign of the quadratic past threshold**: with β the feasible root and x > V_t/V₀, betaPoly x ≤ 0 iff x ≤ β.
    Because betaPoly x = aV₀²(x − β)(x − β′) with β′ = (V_t/V₀)²/β < V_t/V₀ the other root. -/
theorem betaPoly_sign (a V Vt β x : Rat) (ha : 0 < a) (hV : 0 < V) (hVt : 0 ≤ Vt) (h : PowerFactor a V Vt β)
    (hx : x * V > Vt) : betaPoly a V Vt x ≤ 0 ↔ x ≤ β := by
  obtain ⟨h0, hβV⟩ := h
  have hβ : 0 < β := powerFactor_pos a V Vt β hV hVt ⟨h0, hβV⟩
  simp only [betaPoly] at h0 ⊢
  -- factor: β·q(x) = a(x − β)((xV)(βV) − V_t²)
  have f : β * (a * (x * V - Vt) ^ 2 - x * (V - Vt) ^ 2) = a * (x - β) * ((x * V) * (β * V) - Vt * Vt) := by
    have : β * (V - Vt) ^ 2 = a * (β * V - Vt) ^ 2 := by grind
    grind
  have m1 : Vt * Vt ≤ Vt * (β * V) := Rat.mul_le_mul_of_nonneg_left (by grind) hVt
  have m2 : Vt * (β * V) < (x * V) * (β * V) := Rat.mul_lt_mul_of_pos_right hx (by grind)
  have w : 0 < (x * V) * (β * V) - Vt * Vt := by grind
  constructor
  · intro hq
    by_cases hc : x ≤ β
    · exact hc
    · exfalso
      have : 0 < a * (x - β) * ((x * V) * (β * V) - Vt * Vt) := Rat.mul_pos (Rat.mul_pos ha (by grind)) w
      have : β * (a * (x * V - Vt) ^ 2 - x * (V - Vt) ^ 2) ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt hβ); grind
      grind
  · intro hc
    have : a * (x - β) * ((x * V) * (β * V) - Vt * Vt) ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (show x - β ≤ 0 by grind) (Rat.le_of_lt ha)
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt w); grind
    by_cases hq : a * (x * V - Vt) ^ 2 - x * (V - Vt) ^ 2 ≤ 0
    · exact hq
    · exfalso
      have := Rat.mul_pos hβ (show 0 < a * (x * V - Vt) ^ 2 - x * (V - Vt) ^ 2 by grind)
      grind

/-- Bisection on [V_t/V₀, 1]. -/
def bisect (a V Vt : Rat) : Nat → Rat × Rat
  | 0 => (Vt / V, 1)
  | n + 1 =>
    let p := bisect a V Vt n
    let m := (p.1 + p.2) / 2
    if betaPoly a V Vt m ≤ 0 then (m, p.2) else (p.1, m)

/-- **Bisection invariant**: betaPoly(lo) ≤ 0 < betaPoly(hi), so each interval brackets the real root. -/
theorem bisect_invariant (a V Vt : Rat) (ha : 1 < a) (hV : 0 < V) (hVt : 0 < Vt) (hd : Vt < V) (n : Nat) :
    betaPoly a V Vt (bisect a V Vt n).1 ≤ 0 ∧ 0 < betaPoly a V Vt (bisect a V Vt n).2 := by
  induction n with
  | zero => exact ⟨Rat.le_of_lt (betaPoly_at_threshold a V Vt hV hVt hd), betaPoly_at_one a V Vt ha hd⟩
  | succ n ih =>
    simp only [bisect]
    split
    · next h => exact ⟨h, ih.2⟩
    · next h => exact ⟨ih.1, by grind⟩

/-- **Bisection width**: hi − lo = (1 − V_t/V₀)/2ⁿ. -/
theorem bisect_width (a V Vt : Rat) (n : Nat) :
    (bisect a V Vt n).2 - (bisect a V Vt n).1 = (1 - Vt / V) / 2 ^ n := by
  induction n with
  | zero => simp only [bisect, Rat.pow_zero]; grind
  | succ n ih =>
    simp only [bisect]
    have e : (2 : Rat) ^ (n + 1) = 2 ^ n * 2 := Rat.pow_succ 2 n
    have hp : (2 : Rat) ^ n ≠ 0 := by
      have : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
      grind
    rw [e]
    have ih' : (1 - Vt / V) / (2 ^ n * 2) = ((1 - Vt / V) / 2 ^ n) / 2 := by grind
    rw [ih', ← ih]
    split <;> grind

/-- **Pipelining (eq. 3.15)**: an M-level pipelined circuit (C_charge/M) at supply βV₀ keeps the clock iff
    betaPoly M V₀ V_t β = 0; the power ratio is then β². -/
theorem pipelining_factor (k C V Vt β M Ctot f : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (hC : C ≠ 0) (hM : M ≠ 0)
    (h1 : V - Vt ≠ 0) (h2 : β * V - Vt ≠ 0) :
    (tpd k (C / M) (β * V) Vt = tpd k C V Vt ↔ betaPoly M V Vt β = 0) ∧
      power Ctot (β * V) f = powerReduction β * power Ctot V f := by
  refine ⟨?_, power_pipelined Ctot V f β⟩
  rw [eq315 k C V Vt β M hk hV hC hM h1 h2]
  simp only [betaPoly]
  constructor <;> intro h <;> grind

/-- **L-parallel (eq. 3.23)**: L·T_seq clock, same C_charge, supply βV₀: feasible iff betaPoly L V₀ V_t β = 0;
    power (L·C_total)(βV₀)²(f/L) = β² P. -/
theorem parallel_factor (k C V Vt β L Ctot f : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (hC : C ≠ 0) (hL : L ≠ 0)
    (h1 : V - Vt ≠ 0) (h2 : β * V - Vt ≠ 0) :
    (tpd k C (β * V) Vt = L * tpd k C V Vt ↔ betaPoly L V Vt β = 0) ∧
      power (L * Ctot) (β * V) (f / L) = powerReduction β * power Ctot V f := by
  refine ⟨?_, power_parallel L Ctot V f β hL⟩
  rw [eq323 k C V Vt β L hk hV hC h1 h2]
  simp only [betaPoly]
  constructor <;> intro h <;> grind

/-- **General speed-up factor**: any circuit change with C_charge C₁ → C₂ and clock ×ρ (from `voltage_equation`)
    is betaPoly with a = ρ·C₁/C₂. Pipelining: a = M (C₂ = C₁/M, ρ = 1); parallel: a = L (C₂ = C₁, ρ = L). -/
theorem general_factor (k C₁ C₂ V Vt β ρ : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (hC : C₂ ≠ 0) (h1 : V - Vt ≠ 0)
    (h2 : β * V - Vt ≠ 0) :
    tpd k C₂ (β * V) Vt = ρ * tpd k C₁ V Vt ↔ betaPoly (ρ * C₁ / C₂) V Vt β = 0 := by
  rw [voltage_equation k C₁ C₂ V Vt β ρ hk hV h1 h2]
  simp only [betaPoly]
  constructor
  · intro h
    have : C₂ * (ρ * C₁ / C₂ * (β * V - Vt) ^ 2 - β * (V - Vt) ^ 2) = 0 := by grind
    rcases Rat.mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hC
    · exact h0
  · intro h; grind

/-- Example 3.4.1 (M = 2, V₀ = 5, V_t = 0.6) is an instance. -/
theorem ex341_is_factor (β : Rat) : betaPoly 2 5 (3/5) β = 0 ↔ 50 * β ^ 2 - 3136/100 * β + 72/100 = 0 := by
  simp only [betaPoly]; constructor <;> intro h <;> grind

/-- Example 3.4.2 has C_charge 9C_A → 10C_A, so its speed-up is a = L·C₁/C₂ = 2·9/10 = 1.8, not L = 2. -/
theorem ex342_is_factor (β : Rat) : betaPoly (9/5) (33/10) (45/100) β = 0 ↔ 9801/100 * β ^ 2 - 673425/10000 * β + 18225/10000 = 0 := by
  simp only [betaPoly]; constructor <;> intro h <;> grind

end DSP.LowPower
