/-
  Part 19: pipelining and parallel processing for low power. Parhi §3.4, printed p. 74–79 [91–96].

  Book, p. 74: "For CMOS circuits, the propagation delay can be written as T_pd = C_charge·V₀ / (k(V₀ − V_t)²)
  (3.9) where C_charge denotes the capacitance to be charged/discharged in a single clock cycle, i.e., the
  capacitance along the critical path, V₀ is the supply voltage and V_t is the threshold voltage. … The power
  consumption of a CMOS circuit can be estimated using P = C_total·V₀²·f (3.10)". "(3.9) and (3.10) are based on
  simple approximations and are appropriate only for a 1st-order analysis."

  All quantities are rationals (`Rat`, in Lean core); proofs use `grind`.
  * `power_scaled`: with the supply scaled to βV₀, C_total scaled by c and f by 1/c, P = β²·P_seq. Pipelining
    (c = 1, eq. 3.12) and L-parallel (c = L: L times the capacitance at f/L, eq. 3.24) are the two instances.
  * `voltage_equation`: the scaled circuit meets a clock ρ·T_seq with critical-path capacitance C₂ instead of C₁
    iff C₂·β·(V₀ − V_t)² = ρ·C₁·(βV₀ − V_t)². Pipelining (C₂ = C₁/M, ρ = 1) gives eq. 3.15,
    M(βV₀ − V_t)² = β(V₀ − V_t)²; parallel (C₂ = C₁, ρ = L) gives eq. 3.23, L(βV₀ − V_t)² = β(V₀ − V_t)².
  * Examples 3.4.1 (β ≈ 0.6033, 36.4 %) and 3.4.2 (β ≈ 0.6589, 43.41 %): the book's quadratics (3.18), (3.29) are
    derived, and the feasible root is pinned to 4 decimals.
-/
namespace DSP.LowPower

/-- Propagation delay (3.9). -/
def tpd (k C V Vt : Rat) : Rat := C * V / (k * (V - Vt) ^ 2)
/-- Dynamic power (3.10). -/
def power (Ctot V f : Rat) : Rat := Ctot * V ^ 2 * f

/-- **Scaled power**: c times the capacitance, 1/c times the clock, supply βV₀ ⇒ P = β²·P_seq. -/
theorem power_scaled (c Ctot V f β : Rat) (hc : c ≠ 0) : power (c * Ctot) (β * V) (f / c) = β ^ 2 * power Ctot V f := by
  simp only [power]; grind

/-- Eq. 3.12: M-level pipelining at the same clock and supply βV₀: P_pip = β²·P_seq. -/
theorem power_pipelined (Ctot V f β : Rat) : power Ctot (β * V) f = β ^ 2 * power Ctot V f := by
  simp only [power]; grind

/-- Eq. 3.24: L-parallel, L·C_total at f/L and supply βV₀: P_par = β²·P_seq. -/
theorem power_parallel (L Ctot V f β : Rat) (hL : L ≠ 0) : power (L * Ctot) (β * V) (f / L) = β ^ 2 * power Ctot V f :=
  power_scaled L Ctot V f β hL

/-- **Supply-voltage equation**: the circuit with critical-path capacitance C₂ at supply βV₀ is exactly as fast
    as ρ times the original delay (capacitance C₁, supply V₀) iff C₂·β(V₀ − V_t)² = ρ·C₁(βV₀ − V_t)². -/
theorem voltage_equation (k C₁ C₂ V Vt β ρ : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (h1 : V - Vt ≠ 0) (h2 : β * V - Vt ≠ 0) :
    tpd k C₂ (β * V) Vt = ρ * tpd k C₁ V Vt ↔ C₂ * β * (V - Vt) ^ 2 = ρ * C₁ * (β * V - Vt) ^ 2 := by
  simp only [tpd]
  have a : k * (V - Vt) ^ 2 ≠ 0 := by grind
  have b : k * (β * V - Vt) ^ 2 ≠ 0 := by grind
  constructor
  · intro h
    have := congrArg (· * (k * (V - Vt) ^ 2) * (k * (β * V - Vt) ^ 2) / (k * V)) h
    simp only at this
    grind
  · intro h
    grind

/-- Eq. 3.15 (pipelining, C₂ = C₁/M, same clock). -/
theorem eq315 (k C V Vt β M : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (hC : C ≠ 0) (hM : M ≠ 0) (h1 : V - Vt ≠ 0) (h2 : β * V - Vt ≠ 0) :
    tpd k (C / M) (β * V) Vt = tpd k C V Vt ↔ M * (β * V - Vt) ^ 2 = β * (V - Vt) ^ 2 := by
  have := voltage_equation k C (C / M) V Vt β 1 hk hV h1 h2
  rw [Rat.one_mul] at this
  rw [this]
  constructor <;> intro h <;> grind

/-- Eq. 3.23 (L-parallel, same C_charge, clock L·T_seq). -/
theorem eq323 (k C V Vt β L : Rat) (hk : k ≠ 0) (hV : V ≠ 0) (hC : C ≠ 0) (h1 : V - Vt ≠ 0) (h2 : β * V - Vt ≠ 0) :
    tpd k C (β * V) Vt = L * tpd k C V Vt ↔ L * (β * V - Vt) ^ 2 = β * (V - Vt) ^ 2 := by
  rw [voltage_equation k C C V Vt β L hk hV h1 h2]
  constructor <;> intro h <;> grind

/-! ### Example 3.4.1: Fig. 3.8, M = 2, V₀ = 5 V, V_t = 0.6 V -/

/-- Eq. 3.15 with these numbers is the book's quadratic (3.18): 50β² − 31.36β + 0.72 = 0. -/
theorem ex341_quadratic (β : Rat) :
    2 * (β * 5 - 3/5) ^ 2 = β * (5 - 3/5) ^ 2 ↔ 50 * β ^ 2 - 3136/100 * β + 72/100 = 0 := by
  constructor <;> intro h <;> grind

/-- Pin a root of a q(β) = a·β² + b·β + c with a > 0 between lo and hi (q(lo) < 0 < q(hi)), on the branch β > m,
    where m ≥ −b/(2a) − lo (so the factor a(β + lo) + b is positive there). -/
theorem root_between (a b c lo hi m β : Rat) (ha : 0 < a) (h : a * β ^ 2 + b * β + c = 0) (hm : m < β)
    (hlo : a * lo ^ 2 + b * lo + c < 0) (hhi : 0 < a * hi ^ 2 + b * hi + c)
    (hpos : 0 < a * (m + lo) + b) (hhpos : 0 < a * (lo + hi) + b) (hlh : lo < hi) : lo < β ∧ β < hi := by
  constructor
  · by_cases hc : lo < β
    · exact hc
    · exfalso
      have e : a * β ^ 2 + b * β + c = (β - lo) * (a * (β + lo) + b) + (a * lo ^ 2 + b * lo + c) := by grind
      have g : 0 < a * (β - m) := Rat.mul_pos ha (by grind)
      have f : 0 ≤ (lo - β) * (a * (β + lo) + b) := Rat.mul_nonneg (by grind) (by grind)
      grind
  · by_cases hc : β < hi
    · exact hc
    · exfalso
      have e : a * β ^ 2 + b * β + c = (β - hi) * (a * (β + hi) + b) + (a * hi ^ 2 + b * hi + c) := by grind
      have g : 0 ≤ a * (β - lo) := Rat.mul_nonneg (Rat.le_of_lt ha) (by grind)
      have f : 0 ≤ (β - hi) * (a * (β + hi) + b) := Rat.mul_nonneg (by grind) (by grind)
      grind

/-- The feasible root (β·V₀ > V_t, i.e. β > 0.12) lies in (0.6032, 0.6034): V_pip = βV₀ ≈ 3.0165 V (3.19–3.20). -/
theorem ex341_root (β : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hon : β * 5 > 3/5) :
    6032/10000 < β ∧ β < 6034/10000 :=
  root_between 50 (-3136/100) (72/100) (6032/10000) (6034/10000) (12/100) β (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)

/-- Power ratio β² ∈ (36.38 %, 36.41 %): the book's 36.4 % (3.21). -/
theorem ex341_ratio (β : Rat) (h : 6032/10000 < β ∧ β < 6034/10000) : 3638/10000 < β ^ 2 ∧ β ^ 2 < 3641/10000 := by
  obtain ⟨h1, h2⟩ := h
  have p1 : 0 < (β - 6032/10000) * (β + 6032/10000) := Rat.mul_pos (by grind) (by grind)
  have p2 : 0 < (6034/10000 - β) * (β + 6034/10000) := Rat.mul_pos (by grind) (by grind)
  constructor <;> grind

/-! ### Example 3.4.2: 4-tap FIR, 2-parallel, V₀ = 3.3 V, V_t = 0.45 V, C_charge 9C_A → 10C_A -/

/-- `voltage_equation` with C₁ = 9, C₂ = 10, ρ = L = 2 is eq. 3.28, 5β(V₀ − V_t)² = 9(βV₀ − V_t)², i.e. the book's
    quadratic (3.29): 98.01β² − 67.3425β + 1.8225 = 0. -/
theorem ex342_quadratic (β : Rat) :
    10 * β * (33/10 - 45/100) ^ 2 = 2 * 9 * (β * (33/10) - 45/100) ^ 2 ↔
      9801/100 * β ^ 2 - 673425/10000 * β + 18225/10000 = 0 := by
  constructor <;> intro h <;> grind

/-- Feasible root β ∈ (0.6588, 0.6590): V_par ≈ 2.174 V (3.30). -/
theorem ex342_root (β : Rat) (h : 9801/100 * β ^ 2 - 673425/10000 * β + 18225/10000 = 0) (hon : β * (33/10) > 45/100) :
    6588/10000 < β ∧ β < 6590/10000 :=
  root_between (9801/100) (-673425/10000) (18225/10000) (6588/10000) (6590/10000) (1363/10000) β (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)

/-- Power ratio β² ∈ (43.40 %, 43.43 %): the book's 43.41 % (3.31). -/
theorem ex342_ratio (β : Rat) (h : 6588/10000 < β ∧ β < 6590/10000) : 4340/10000 < β ^ 2 ∧ β ^ 2 < 4343/10000 := by
  obtain ⟨h1, h2⟩ := h
  have p1 : 0 < (β - 6588/10000) * (β + 6588/10000) := Rat.mul_pos (by grind) (by grind)
  have p2 : 0 < (6590/10000 - β) * (β + 6590/10000) := Rat.mul_pos (by grind) (by grind)
  constructor <;> grind

end DSP.LowPower
