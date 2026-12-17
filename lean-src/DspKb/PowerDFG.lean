/-
  Part 20: power analysis on graphs. Reusable functions for any DFG with a capacitance per node, and low-power
  pipelining derived from them; Example 3.4.1 (printed p. 75–76 [92–93]) computed on the actual graphs.

  * `capGraph g cap`: the DFG with node weights = capacitances (in units of one adder, C_A).
  * `ChargeCap g cap C`: C_charge = C, the largest capacitance on any delay-free path: what is charged in one
    clock ("the capacitance along the critical path", p. 74). It is the critical path of `capGraph`, so all the
    timing machinery applies.
  * `totalCap g cap`: C_total = Σ over the nodes.
  * `clockPeriod`, `circuitPower`: (3.9) and (3.10) applied to a graph at supply V.
  * `pipelining_keeps_totalCap`, `pipelining_chargeCap_le`: a cutset-pipelined DFG (`latchCut`) has the same
    C_total and C_charge ≤ the original, for every DFG and cut.
  * `lowPower_same_rate`: for any two graphs with equal C_total, running G′ at supply βV₀ with the same clock as G
    is possible iff C₂β(V₀ − V_t)² = C₁(βV₀ − V_t)², and then P(G′) = β²·P(G). With M = C₁/C₂ this is eq. 3.15.
  * Example 3.4.1 on Fig. 3.7 → Fig. 3.8 (Fig. 3.8 = `latchCut` of the split Fig. 3.7): C_charge 6 → 3, C_total
    17 = 17, so M = 2; then β, V and the power ratio, checked against the book's numbers.
-/
import DspKb.Power
import DspKb.Pipeline

namespace DSP.LowPower

/-! ### Reusable functions on any DFG -/

/-- The DFG with each node weighted by its capacitance. -/
def capGraph (g : DFG) (cap : Nat → Nat) : DFG := { g with time := cap }

/-- C_charge: the largest total capacitance on a delay-free path (charged within one clock). -/
def ChargeCap (g : DFG) (cap : Nat → Nat) (C : Nat) : Prop := (capGraph g cap).CriticalPath C

/-- C_total: the capacitance of all nodes. -/
def totalCap (g : DFG) (cap : Nat → Nat) : Nat := ((List.range g.numNodes).map cap).sum

/-- Clock period of a graph by (3.9): the propagation delay of its charged capacitance C (units of Cu). -/
def clockPeriod (k Cu : Rat) (C : Nat) (V Vt : Rat) : Rat := tpd k ((C : Rat) * Cu) V Vt

/-- Power of a graph by (3.10). -/
def circuitPower (g : DFG) (cap : Nat → Nat) (Cu V f : Rat) : Rat := power ((totalCap g cap : Rat) * Cu) V f

/-- C_charge is unique when it exists. -/
theorem chargeCap_unique {g : DFG} {cap : Nat → Nat} {C C' : Nat} (h : ChargeCap g cap C) (h' : ChargeCap g cap C') : C = C' :=
  Nat.le_antisymm (h.min_clock h'.1) (h'.min_clock h.1)

/-- **Pipelining keeps C_total** (same nodes, same capacitances), for every DFG and cut. -/
theorem pipelining_keeps_totalCap (g : DFG) (S : Nat → Bool) (cap : Nat → Nat) :
    totalCap (g.latchCut S) cap = totalCap g cap := rfl

/-- **Pipelining never increases C_charge**, for every DFG and cut. -/
theorem pipelining_chargeCap_le (g : DFG) (S : Nat → Bool) (cap : Nat → Nat) (C C' : Nat)
    (h : ChargeCap g cap C) (h' : ChargeCap (g.latchCut S) cap C') : C' ≤ C :=
  DFG.latchCut_criticalPath_le (capGraph g cap) S C C' h h'

/-- **Low power at the same sample rate, any two graphs**: if G′ has the same C_total as G and C_charge C₂
    (G has C₁), running G′ at βV₀ with G's clock is exactly the condition C₂β(V₀ − V_t)² = C₁(βV₀ − V_t)²,
    and then P(G′) = β²·P(G). -/
theorem lowPower_same_rate (g g' : DFG) (cap cap' : Nat → Nat) (C₁ C₂ : Nat)
    (_h1 : ChargeCap g cap C₁) (_h2 : ChargeCap g' cap' C₂) (htot : totalCap g' cap' = totalCap g cap)
    (k Cu V Vt β f : Rat) (hk : k ≠ 0) (hCu : Cu ≠ 0) (hV : V ≠ 0) (hd1 : V - Vt ≠ 0) (hd2 : β * V - Vt ≠ 0) :
    (clockPeriod k Cu C₂ (β * V) Vt = clockPeriod k Cu C₁ V Vt ↔
        (C₂ : Rat) * β * (V - Vt) ^ 2 = C₁ * (β * V - Vt) ^ 2) ∧
      circuitPower g' cap' Cu (β * V) f = β ^ 2 * circuitPower g cap Cu V f := by
  constructor
  · simp only [clockPeriod]
    have := voltage_equation k ((C₁ : Rat) * Cu) ((C₂ : Rat) * Cu) V Vt β 1 hk hV hd1 hd2
    rw [Rat.one_mul] at this
    rw [this]
    constructor
    · intro h
      have e : ((C₂ : Rat) * β * (V - Vt) ^ 2 - C₁ * (β * V - Vt) ^ 2) * Cu = 0 := by grind
      rcases Rat.mul_eq_zero.1 e with h0 | h0
      · grind
      · exact absurd h0 hCu
    · intro h; grind
  · simp only [circuitPower, htot]; exact power_pipelined _ V f β

/-- **M-level pipelining for low power on any DFG** (eq. 3.15): if pipelining divides C_charge by M
    (C₁ = M·C₂), the same-clock condition becomes β(V₀ − V_t)² = M(βV₀ − V_t)², and P_pip = β²·P_seq. -/
theorem lowPower_pipelined_M (g : DFG) (S : Nat → Bool) (cap : Nat → Nat) (C₁ C₂ M : Nat)
    (h1 : ChargeCap g cap C₁) (h2 : ChargeCap (g.latchCut S) cap C₂) (hM : C₁ = M * C₂) (hC₂ : C₂ ≠ 0)
    (k Cu V Vt β f : Rat) (hk : k ≠ 0) (hCu : Cu ≠ 0) (hV : V ≠ 0) (hd1 : V - Vt ≠ 0) (hd2 : β * V - Vt ≠ 0) :
    (clockPeriod k Cu C₂ (β * V) Vt = clockPeriod k Cu C₁ V Vt ↔ β * (V - Vt) ^ 2 = M * (β * V - Vt) ^ 2) ∧
      circuitPower (g.latchCut S) cap Cu (β * V) f = β ^ 2 * circuitPower g cap Cu V f := by
  obtain ⟨e, p⟩ := lowPower_same_rate g (g.latchCut S) cap cap C₁ C₂ h1 h2 rfl k Cu V Vt β f hk hCu hV hd1 hd2
  refine ⟨?_, p⟩
  rw [e, hM]
  have hc : (C₂ : Rat) ≠ 0 := by exact_mod_cast hC₂
  push_cast
  constructor
  · intro h
    have z : (C₂ : Rat) * (β * (V - Vt) ^ 2 - M * (β * V - Vt) ^ 2) = 0 := by grind
    rcases Rat.mul_eq_zero.1 z with h0 | h0
    · exact absurd h0 hc
    · grind
  · intro h; grind

/-! ### Example 3.4.1 on the graphs -/

/-- Capacitances (units of C_A): Fig. 3.7 nodes x, ×c, ×b, ×a, adder, adder; the multiplier is 5 C_A. -/
def cap37 : Nat → Nat := fun v => [0, 5, 5, 5, 1, 1].getD v 0
/-- Fig. 3.8 nodes x, m1 ×3, m2 ×3, adder ×2; m1 = 3 C_A, m2 = 2 C_A (p. 76). -/
def cap38 : Nat → Nat := fun v => [0, 3, 3, 3, 2, 2, 2, 1, 1].getD v 0

/-- The graphs: Fig. 3.7 and Fig. 3.8 = `latchCut fineCut` of the split Fig. 3.7 (timing as in `fig37_cp`, `fig38_cp`). -/
def g37 : DFG := DFG.ofList [0, 10, 10, 10, 2, 2] (FnDFG.fig37 1 1 1).edges
def g38 : DFG := DFG.ofList [0, 6, 6, 6, 4, 4, 4, 2, 2] (FnDFG.fig38 id id id id id id).edges

/-- Fig. 3.8's edges are those of the cutset-pipelined split graph (FnDFG.fig38 = latchCut fineCut). -/
theorem g38_is_cutset_pipelined :
    (FnDFG.fig38 id id id id id id) = (FnDFG.fig38Split id id id id id id).latchCut FnDFG.fineCut := rfl

/-- (3.16): C_charge of Fig. 3.7 is C_M + C_A = 6 C_A (path ×b → adder). -/
theorem g37_chargeCap : ChargeCap g37 cap37 6 :=
  show (DFG.ofList [0, 5, 5, 5, 1, 1] (FnDFG.fig37 1 1 1).edges).CriticalPath 6 from
  DFG.criticalPath_ofList [0, 5, 5, 5, 1, 1] [0, 5, 5, 5, 6, 6] _ 6 [2, 4] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨2, 4, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)

/-- (3.17): C_charge of Fig. 3.8 is C_m1 = C_m2 + C_A = 3 C_A. -/
theorem g38_chargeCap : ChargeCap g38 cap38 3 :=
  show (DFG.ofList [0, 3, 3, 3, 2, 2, 2, 1, 1] (FnDFG.fig38 id id id id id id).edges).CriticalPath 3 from
  DFG.criticalPath_ofList [0, 3, 3, 3, 2, 2, 2, 1, 1] [0, 3, 3, 3, 2, 2, 2, 3, 3] _ 3 [1] rfl (by decide) (by decide) (by decide) trivial (by decide)

/-- "Notice that the total capacitance does not change": 17 C_A in both. -/
theorem totalCap_37_38 : totalCap g37 cap37 = 17 ∧ totalCap g38 cap38 = 17 := by decide

/-- Pipelining level M = C_charge ratio = 2, the same as the critical-path ratio 12/6 in u.t. -/
theorem ex341_M : 6 = 2 * 3 ∧ 12 = 2 * 6 := by decide

/-- **Example 3.4.1 from the graphs**: Fig. 3.8 at supply 5β V with Fig. 3.7's clock (V₀ = 5 V, V_t = 0.6 V) iff
    the book's quadratic (3.18) holds, and then its power is β² of Fig. 3.7's. -/
theorem ex341_graph (k Cu β f : Rat) (hk : k ≠ 0) (hCu : Cu ≠ 0) (hon : β * 5 - 3/5 ≠ 0) :
    (clockPeriod k Cu 3 (β * 5) (3/5) = clockPeriod k Cu 6 5 (3/5) ↔ 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) ∧
      circuitPower g38 cap38 Cu (β * 5) f = β ^ 2 * circuitPower g37 cap37 Cu 5 f := by
  obtain ⟨h1, h2⟩ := lowPower_same_rate g37 g38 cap37 cap38 6 3 g37_chargeCap g38_chargeCap
    (by rw [totalCap_37_38.1, totalCap_37_38.2]) k Cu 5 (3/5) β f hk hCu (by decide) (by grind) hon
  refine ⟨?_, h2⟩
  rw [h1]
  norm_cast
  constructor <;> intro h <;> grind

/-- The exact feasible root, to 5 decimals: β ∈ (0.60333, 0.60334), so V = 5β ∈ (3.01665, 3.0167) V and the
    power ratio β² ∈ (36.40 %, 36.41 %). -/
theorem ex341_exact (β : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hon : β * 5 > 3/5) :
    60333/100000 < β ∧ β < 60334/100000 ∧ 301665/100000 < 5 * β ∧ 5 * β < 30167/10000 ∧
      3640/10000 < β ^ 2 ∧ β ^ 2 < 3641/10000 := by
  obtain ⟨l, u⟩ := root_between 50 (-3136/100) (72/100) (60333/100000) (60334/100000) (12/100) β (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have p1 : 0 < (β - 60333/100000) * (β + 60333/100000) := Rat.mul_pos (by grind) (by grind)
  have p2 : 0 < (60334/100000 - β) * (β + 60334/100000) := Rat.mul_pos (by grind) (by grind)
  refine ⟨l, u, by grind, by grind, by grind, by grind⟩

/-- **Tally with the book** (3.19)–(3.21): β = 0.6033 is the exact root rounded to 4 decimals; the book's
    V_pip = 3.0165 V is 5 × 0.6033 and lies just below the exact 3.01666… V (rounding of β, 0.0002 V); the ratio
    36.4 % agrees. The rejected root lies in (0.0238, 0.0239) (book: 0.0239), i.e. below V_t / V₀ = 0.12. -/
theorem ex341_tally (β : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hon : β * 5 > 3/5) :
    (β - 6033/10000 < 1/20000 ∧ 6033/10000 - β < 1/20000) ∧ (5 : Rat) * (6033/10000) = 30165/10000 ∧
      30165/10000 < 5 * β ∧ (364/1000 - β ^ 2 < 1/2000 ∧ β ^ 2 - 364/1000 < 1/2000) := by
  obtain ⟨l, u, v1, _, r1, r2⟩ := ex341_exact β h hon
  refine ⟨⟨by grind, by grind⟩, by grind, by grind, ⟨by grind, by grind⟩⟩

theorem ex341_other_root (β : Rat) (h : 50 * β ^ 2 - 3136/100 * β + 72/100 = 0) (hlow : β < 12/100) (_hpos : 0 < β) :
    238/10000 < β ∧ β < 239/10000 := by
  -- on (0, 0.12) the quadratic is decreasing: q(β) − q(c) = (β − c)(50(β + c) − 31.36) with 50(β + c) − 31.36 < 0
  constructor
  · by_cases hc : 238/10000 < β
    · exact hc
    · exfalso
      have e : 50 * β ^ 2 - 3136/100 * β + 72/100 = (β - 238/10000) * (50 * (β + 238/10000) - 3136/100) + (50 * (238/10000) ^ 2 - 3136/100 * (238/10000) + 72/100) := by grind
      have f : 0 ≤ (238/10000 - β) * (3136/100 - 50 * (β + 238/10000)) := Rat.mul_nonneg (by grind) (by grind)
      grind
  · by_cases hc : β < 239/10000
    · exact hc
    · exfalso
      have e : 50 * β ^ 2 - 3136/100 * β + 72/100 = (β - 239/10000) * (50 * (β + 239/10000) - 3136/100) + (50 * (239/10000) ^ 2 - 3136/100 * (239/10000) + 72/100) := by grind
      have f : 0 ≤ (β - 239/10000) * (3136/100 - 50 * (β + 239/10000)) := Rat.mul_nonneg (by grind) (by grind)
      grind

end DSP.LowPower
