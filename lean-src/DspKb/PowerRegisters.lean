/-
  Part 22: delay elements have capacitance too. The book's examples neglect it: Problem 3.10 says "Neglect the
  propagation delay and capacitance of delay elements in calculation of critical path or power consumption"
  (printed p. 86 [103]), while Problem 3.11 (p. 87 [104]) adds a latch capacitance per pipelining stage.

  Model: every delay unit (one register of the word) adds capacitance C_R, switched every clock (its clock load
  included). Register propagation delay stays neglected, so C_charge is unchanged.

  * `totalCapR g cap C_R = C_nodes + C_R · D(G)`: total capacitance with registers; C_R = 0 is the book's model.
  * `latchCut_totalCapR`: cutset pipelining adds exactly C_R·|cutset| (k levels: C_R·k·|C|, from the delay-count
    theorems).
  * `power_with_registers`: at the same clock and supply βV₀, P′/P = β²·(1 + C_R·ΔD/C_total) for any graph pair
    with equal node capacitance and ΔD extra delays.
  * `breakEven`: P′ < P ⇔ C_R·(β²(D + ΔD) − D) < C_nodes·(1 − β²). So if β²(D + ΔD) ≤ D pipelining saves for
    every C_R; otherwise it saves iff C_R < C_nodes(1 − β²)/(β²(D + ΔD) − D).
  * Example 3.4.1 redone: D = 2 → 5, C_nodes = 17 C_A; β²·5 < 2, so Fig. 3.8 saves power for every C_R, and
    P′/P rises from 36.4 % (C_R = 0) towards at most 91.03 % (C_R → ∞); 42.1 % at C_R = C_A.
-/
import DspKb.PowerDFG
import DspKb.PowerFactor

namespace DSP.LowPower

/-- Total capacitance including registers: C_nodes + C_R · (number of delay units). -/
def totalCapR (g : DFG) (cap : Nat → Nat) (CR : Rat) : Rat := (totalCap g cap : Rat) + CR * (g.delayCount : Rat)

/-- The book's model is the special case C_R = 0. -/
theorem totalCapR_zero (g : DFG) (cap : Nat → Nat) : totalCapR g cap 0 = totalCap g cap := by
  simp only [totalCapR]; grind

/-- **Pipelining adds C_R per cut edge**, for every DFG and cut. -/
theorem latchCut_totalCapR (g : DFG) (S : Nat → Bool) (cap : Nat → Nat) (CR : Rat) :
    totalCapR (g.latchCut S) cap CR = totalCapR g cap CR + CR * ((g.cutset S).length : Rat) := by
  simp only [totalCapR, DFG.latchCut_delayCount, pipelining_keeps_totalCap]
  push_cast; grind

/-- **Corrected power ratio**: same node capacitance, ΔD extra delays, supply βV₀, same clock:
    P′ = β²·(1 + C_R·ΔD/C_total)·P, with C_total including the original registers. -/
theorem power_with_registers (Cn CR D ΔD V f β : Rat) (hC : Cn + CR * D ≠ 0) :
    power (Cn + CR * (D + ΔD)) (β * V) f = β ^ 2 * (1 + CR * ΔD / (Cn + CR * D)) * power (Cn + CR * D) V f := by
  simp only [power]
  have e : 1 + CR * ΔD / (Cn + CR * D) = (Cn + CR * (D + ΔD)) / (Cn + CR * D) := by
    grind
  rw [e]
  have : (Cn + CR * (D + ΔD)) / (Cn + CR * D) * (Cn + CR * D) = Cn + CR * (D + ΔD) := Rat.div_mul_cancel hC
  grind

/-- For pipelining by `latchCut`: ΔD = |cutset|. -/
theorem latchCut_power (g : DFG) (S : Nat → Bool) (cap : Nat → Nat) (CR V f β : Rat) (hC : totalCapR g cap CR ≠ 0) :
    power (totalCapR (g.latchCut S) cap CR) (β * V) f =
      β ^ 2 * (1 + CR * ((g.cutset S).length : Rat) / totalCapR g cap CR) * power (totalCapR g cap CR) V f := by
  rw [latchCut_totalCapR]
  simp only [totalCapR] at hC ⊢
  have := power_with_registers (totalCap g cap) CR (g.delayCount) ((g.cutset S).length) V f β hC
  rw [← this]; congr 1; grind

/-- **Break-even**: with V₀, f > 0, pipelining saves power iff C_R(β²(D + ΔD) − D) < C_nodes(1 − β²). -/
theorem breakEven (Cn CR D ΔD V f β : Rat) (hV : V ≠ 0) (hf : 0 < f) :
    power (Cn + CR * (D + ΔD)) (β * V) f < power (Cn + CR * D) V f ↔
      CR * (β ^ 2 * (D + ΔD) - D) < Cn * (1 - β ^ 2) := by
  simp only [power]
  have hv : 0 < V * V := by
    by_cases h : 0 < V
    · exact Rat.mul_pos h h
    · have : 0 < (-V) * (-V) := Rat.mul_pos (by grind) (by grind)
      grind
  have hp : 0 < V ^ 2 * f := by have := Rat.mul_pos hv hf; grind
  have key : (Cn + CR * D) * V ^ 2 * f - (Cn + CR * (D + ΔD)) * (β * V) ^ 2 * f =
      (Cn * (1 - β ^ 2) - CR * (β ^ 2 * (D + ΔD) - D)) * (V ^ 2 * f) := by grind
  constructor
  · intro h
    by_cases c : CR * (β ^ 2 * (D + ΔD) - D) < Cn * (1 - β ^ 2)
    · exact c
    · exfalso
      have := Rat.mul_le_mul_of_nonneg_right (show Cn * (1 - β ^ 2) - CR * (β ^ 2 * (D + ΔD) - D) ≤ 0 by grind) (Rat.le_of_lt hp)
      grind
  · intro h
    have := Rat.mul_pos (show 0 < Cn * (1 - β ^ 2) - CR * (β ^ 2 * (D + ΔD) - D) by grind) hp
    grind

/-- If β²(D + ΔD) ≤ D and β² < 1 (with C_nodes > 0, C_R ≥ 0), pipelining saves power whatever C_R is. -/
theorem saves_for_all_CR (Cn CR D ΔD β : Rat) (hCn : 0 < Cn) (hCR : 0 ≤ CR) (hb : β ^ 2 < 1)
    (hD : β ^ 2 * (D + ΔD) ≤ D) : CR * (β ^ 2 * (D + ΔD) - D) < Cn * (1 - β ^ 2) := by
  have a := Rat.mul_le_mul_of_nonneg_left (show β ^ 2 * (D + ΔD) - D ≤ 0 by grind) hCR
  have b := Rat.mul_pos hCn (show 0 < 1 - β ^ 2 by grind)
  grind

/-! ### Example 3.4.1 with register capacitance -/

/-- Fig. 3.7 has 2 delays, Fig. 3.8 has 5 (3 added by the fine-grain cut). -/
theorem delays_37_38 : g37.delayCount = 2 ∧ g38.delayCount = 5 := by decide

/-- **Example 3.4.1 with registers**: for every C_R ≥ 0 (units of C_A), Fig. 3.8 at 5β V uses less power than
    Fig. 3.7 at 5 V, and the ratio is β²(17 + 5C_R)/(17 + 2C_R) < β²·5/2 < 0.9103. -/
theorem ex341_registers (β CR f : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hon : β * 5 > 3/5)
    (hCR : 0 ≤ CR) (hf : 0 < f) :
    power (17 + CR * (2 + 3)) (β * 5) f < power (17 + CR * 2) 5 f ∧
      power (17 + CR * (2 + 3)) (β * 5) f ≤ β ^ 2 * (5 / 2) * power (17 + CR * 2) 5 f ∧ β ^ 2 * (5 / 2) < 9103/10000 := by
  obtain ⟨_, _, _, _, r1, r2⟩ := ex341_exact β h hon
  refine ⟨?_, ?_, by grind⟩
  · rw [breakEven 17 CR 2 3 5 f β (by decide) hf]
    exact saves_for_all_CR 17 CR 2 3 β (by decide) hCR (by grind) (by grind)
  · simp only [power]
    have hb : 0 ≤ β ^ 2 * f := Rat.mul_nonneg (by grind) (Rat.le_of_lt hf)
    have d : 0 ≤ (5 / 2 * (17 + CR * 2) - (17 + CR * (2 + 3))) * (25 * (β ^ 2 * f)) :=
      Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by decide) hb)
    grind

/-- At C_R = C_A (a register as costly as an adder): P′/P = β²·22/19 ∈ (42.14 %, 42.16 %). -/
theorem ex341_CR_one (β : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hon : β * 5 > 3/5) :
    4214/10000 < β ^ 2 * (22 / 19) ∧ β ^ 2 * (22 / 19) < 4216/10000 := by
  obtain ⟨_, _, _, _, r1, r2⟩ := ex341_exact β h hon
  constructor <;> grind

end DSP.LowPower
