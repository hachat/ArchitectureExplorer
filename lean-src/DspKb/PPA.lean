/-
  Part 29: a parametric Power–Performance–Area (PPA) model, its relation to the algorithmic intrinsics, and Pareto
  optimality of a weighted cost (for OpenEvolve / e-graph design-space exploration).

  The book's first-order models are reused unchanged: propagation delay T_pd = C_charge·V₀ / (k(V₀ − V_t)²) (3.9) and
  dynamic power P = C_total·V₀²·f (3.10) (Parhi §3.4, printed p. 74 [91]); area is the linear model of Area.lean.

  **Algorithmic intrinsics** (`Intrinsics`, technology-free, per iteration = one clock cycle):
    (1) operations: multipliers M, adders A;           (2) memory: delay elements R (words of state);
    (3) degree of parallelism L (samples per iteration); (4) data transfer: words crossing the boundary per iteration IO;
    plus the composition of the critical path (cpM multipliers, cpA adders on it).
  **Independent technology / operating variables** (`Tech`): T_M, T_A (delays at V₀); switched capacitance per
  multiplier, adder, register and transferred word (C_M, C_A, C_R, C_IO, activity included); area per unit
  (A_M, A_A, A_R, A_IO); supply V₀ and threshold V_t; the word length W enters through `Tech.word`. The operating
  point is the supply V and the required sample period T_s.

  **Metrics** (all `Rat`):
    T_cp(V)  = (cpM·T_M + cpA·T_A)·δ(V),  δ(V) = V(V₀ − V_t)² / (V₀(V − V_t)²)    critical path at supply V (3.9)
    area     = A_M·M + A_A·A + A_R·R + A_IO·IO
    C_iter   = C_M·M + C_A·A + C_R·R + C_IO·IO                                     switched capacitance per iteration
    at the required rate the clock is L·T_s:  P = C_iter·V² / (L·T_s)              (3.10 with f = 1/(L·T_s))
    feasible ⇔ T_cp(V) ≤ L·T_s;  data rate = IO / (L·T_s) words per time unit;  energy per sample = C_iter·V²/L.

  **Two stages.** (i) Target-independent (the generic graph, before synthesis): the objectives are the intrinsics
  themselves (`absObj`: resources M, A, R, IO; work per sample M/L, A/L, R/L, IO/L; critical-path operations per
  sample cpM/L, cpA/L), compared by `IntrLe` / `IntrDominates`. `intrLe_sound` proves this comparison is safe for
  every later target: whatever admissible technology is chosen at synthesis, the better design stays no worse in area,
  energy per sample, power at any rate and sample period. (ii) Target-dependent (later, at synthesis): `Tech` maps the
  intrinsics to P, T, A in physical units; the book's §3.4 supply-scaling results live there. Between the two,
  the relative model is still generic: `relative_invariant` proves that P, A, T relative to a baseline design depend
  only on technology RATIOS (T_M : T_A, C_M : C_A : C_R : C_IO, A_M : … , V_t/V₀) and β = V/V₀.

  Theorems:
  * `power_eq_energy_rate`: P = (energy per sample)·(sample rate); `dataRate_eq`: data rate = (IO/L)·(1/T_s), so
    for a block design (IO = L·(n_in + n_out)) the I/O rate is fixed by the sample rate, whatever L (`dataRate_block`).
  * `area_mono`, `cap_mono`: area and power are monotone in every intrinsic (non-negative technology).
  * `feasible_iff`: the rate is met iff the critical path fits L sample periods.
  * `replicate_*` (L-fold replication, the book's L-parallel model): area ×L, same power at the same rate and supply,
    L times the timing slack; `pipeline_*`: ΔR registers cost A_R·ΔR area and C_R·ΔR·V²/(L·T_s) power.
  * `scaled_power`: at supply βV₀ the power is β²·P(V₀) (eq. 3.12/3.24); `beta_meets_rate`: if β is the root of the
    book's betaPoly with a = L·T_s / T_cp(V₀) (`PowerFactor`), the scaled circuit meets the rate exactly.
  * Pareto: `Dominates`, `ParetoOptimal`, a parametric weighted cost J_w = w_P·P + w_T·T + w_A·A (normalised by
    reference values in `costNorm`); `weighted_min_pareto`: a minimiser of J_w with positive weights is Pareto-optimal
    (also inside any constraint-filtered set); `pareto_exists`: every non-empty candidate list has a Pareto point.
-/
import DspKb.PowerFactor

namespace DSP.PPA
open DSP.LowPower

/-! ### Intrinsics and technology -/

/-- Algorithmic intrinsics of an architecture, per iteration (one clock cycle). -/
structure Intrinsics where
  mults : Nat   -- (1) operations: multipliers
  adds : Nat    -- (1) operations: two-input adders
  regs : Nat    -- (2) memory: delay elements (words)
  par : Nat     -- (3) degree of parallelism L: samples per iteration
  io : Nat      -- (4) data transfer: words in + out per iteration
  cpM : Nat     -- multipliers on the critical path
  cpA : Nat     -- adders on the critical path
  deriving Repr, DecidableEq

/-- Technology and model parameters (independent variables). Delays are at the reference supply V₀. -/
structure Tech where
  TM : Rat
  TA : Rat
  CM : Rat
  CA : Rat
  CR : Rat
  CIO : Rat
  AM : Rat
  AA : Rat
  AR : Rat
  AIO : Rat
  V0 : Rat
  Vt : Rat
  deriving Repr

/-- Non-negative capacitances and areas. -/
def Tech.Nonneg (t : Tech) : Prop :=
  0 ≤ t.CM ∧ 0 ≤ t.CA ∧ 0 ≤ t.CR ∧ 0 ≤ t.CIO ∧ 0 ≤ t.AM ∧ 0 ≤ t.AA ∧ 0 ≤ t.AR ∧ 0 ≤ t.AIO

/-- Word-length model for W-bit words (array multiplier ∝ W², adder/register/word transfer ∝ W), with the book's
    T_M = 2, T_A = 1 u.t. and the supply of Example 3.4.1 (V₀ = 5 V, V_t = 0.6 V). I/O costs default to 0 (book). -/
def Tech.word (W : Nat) : Tech :=
  { TM := 2, TA := 1, CM := W * W, CA := W, CR := W, CIO := 0, AM := W * W, AA := W, AR := W, AIO := 0, V0 := 5, Vt := 3/5 }

/-! ### Metrics -/

/-- Critical path at V₀ (u.t.). -/
def cp0 (x : Intrinsics) (t : Tech) : Rat := x.cpM * t.TM + x.cpA * t.TA
/-- Delay factor of (3.9) at supply V relative to V₀ (C_charge cancels). -/
def delayFactor (t : Tech) (V : Rat) : Rat := V * (t.V0 - t.Vt) ^ 2 / (t.V0 * (V - t.Vt) ^ 2)
/-- Critical path at supply V. -/
def cp (x : Intrinsics) (t : Tech) (V : Rat) : Rat := cp0 x t * delayFactor t V
def area (x : Intrinsics) (t : Tech) : Rat := t.AM * x.mults + t.AA * x.adds + t.AR * x.regs + t.AIO * x.io
/-- Switched capacitance per iteration (C_total of (3.10) plus registers and I/O). -/
def capIter (x : Intrinsics) (t : Tech) : Rat := t.CM * x.mults + t.CA * x.adds + t.CR * x.regs + t.CIO * x.io
/-- Clock period when the design runs exactly at sample period Ts. -/
def clockAt (x : Intrinsics) (Ts : Rat) : Rat := x.par * Ts
/-- Power at supply V and sample period Ts: (3.10) with f = 1/(L·Ts). -/
def powerAt (x : Intrinsics) (t : Tech) (V Ts : Rat) : Rat := power (capIter x t) V (1 / clockAt x Ts)
def energyPerSample (x : Intrinsics) (t : Tech) (V : Rat) : Rat := capIter x t * V ^ 2 / x.par
/-- Words per time unit crossing the boundary. -/
def dataRate (x : Intrinsics) (Ts : Rat) : Rat := x.io / clockAt x Ts
/-- The rate is met at supply V. -/
def Feasible (x : Intrinsics) (t : Tech) (V Ts : Rat) : Prop := cp x t V ≤ clockAt x Ts

theorem delayFactor_V0 (t : Tech) (h0 : t.V0 ≠ 0) (h1 : t.V0 - t.Vt ≠ 0) : delayFactor t t.V0 = 1 := by
  simp only [delayFactor]
  have : t.V0 * (t.V0 - t.Vt) ^ 2 ≠ 0 := by grind
  grind

theorem cp_V0 (x : Intrinsics) (t : Tech) (h0 : t.V0 ≠ 0) (h1 : t.V0 - t.Vt ≠ 0) : cp x t t.V0 = cp0 x t := by
  simp only [cp, delayFactor_V0 t h0 h1]; grind

/-- **Power = energy per sample × sample rate.** -/
theorem power_eq_energy_rate (x : Intrinsics) (t : Tech) (V Ts : Rat) (hL : x.par ≠ 0) (hT : Ts ≠ 0) :
    powerAt x t V Ts = energyPerSample x t V * (1 / Ts) := by
  simp only [powerAt, power, energyPerSample, clockAt]
  have : ((x.par : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  grind

/-- **Data transfer rate = words per sample × sample rate.** -/
theorem dataRate_eq (x : Intrinsics) (Ts : Rat) (hL : x.par ≠ 0) (hT : Ts ≠ 0) :
    dataRate x Ts = ((x.io : Rat) / x.par) * (1 / Ts) := by
  simp only [dataRate, clockAt]
  have : ((x.par : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  grind

/-- A block design with n_in inputs and n_out outputs per sample (IO = L·(n_in + n_out)) transfers
    (n_in + n_out)/T_s words per time unit, independent of L. -/
theorem dataRate_block (x : Intrinsics) (nin nout : Nat) (Ts : Rat) (hL : x.par ≠ 0) (hT : Ts ≠ 0)
    (hio : x.io = x.par * (nin + nout)) : dataRate x Ts = ((nin + nout : Nat) : Rat) / Ts := by
  rw [dataRate_eq x Ts hL hT, hio]
  have : ((x.par : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  push_cast
  grind

theorem feasible_iff (x : Intrinsics) (t : Tech) (V Ts : Rat) :
    Feasible x t V Ts ↔ cp0 x t * delayFactor t V ≤ x.par * Ts := Iff.rfl

/-- Componentwise order on intrinsics (fewer operations, registers and transfers). -/
def Intrinsics.LeRes (x y : Intrinsics) : Prop := x.mults ≤ y.mults ∧ x.adds ≤ y.adds ∧ x.regs ≤ y.regs ∧ x.io ≤ y.io

private theorem lin_mono (a b c d : Rat) (m₁ m₂ a₁ a₂ r₁ r₂ i₁ i₂ : Nat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h1 : m₁ ≤ m₂) (h2 : a₁ ≤ a₂) (h3 : r₁ ≤ r₂) (h4 : i₁ ≤ i₂) :
    a * m₁ + b * a₁ + c * r₁ + d * i₁ ≤ a * m₂ + b * a₂ + c * r₂ + d * i₂ := by
  have e1 : (m₁ : Rat) ≤ m₂ := by exact_mod_cast h1
  have e2 : (a₁ : Rat) ≤ a₂ := by exact_mod_cast h2
  have e3 : (r₁ : Rat) ≤ r₂ := by exact_mod_cast h3
  have e4 : (i₁ : Rat) ≤ i₂ := by exact_mod_cast h4
  have f1 := Rat.mul_le_mul_of_nonneg_left e1 ha
  have f2 := Rat.mul_le_mul_of_nonneg_left e2 hb
  have f3 := Rat.mul_le_mul_of_nonneg_left e3 hc
  have f4 := Rat.mul_le_mul_of_nonneg_left e4 hd
  grind

/-- **Area is monotone in the intrinsics.** -/
theorem area_mono (x y : Intrinsics) (t : Tech) (ht : t.Nonneg) (h : x.LeRes y) : area x t ≤ area y t := by
  obtain ⟨_, _, _, _, a1, a2, a3, a4⟩ := ht
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact lin_mono _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 a4 h1 h2 h3 h4

/-- **Switched capacitance (hence power at a fixed V, L, Ts) is monotone in the intrinsics.** -/
theorem cap_mono (x y : Intrinsics) (t : Tech) (ht : t.Nonneg) (h : x.LeRes y) : capIter x t ≤ capIter y t := by
  obtain ⟨c1, c2, c3, c4, _, _, _, _⟩ := ht
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact lin_mono _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 h1 h2 h3 h4

/-! ### Transformations as maps on intrinsics -/

/-- L-fold replication (the book's L-parallel model, §3.3/3.4.2): L times every resource and transfer, L samples
    per iteration, same critical path. -/
def replicate (x : Intrinsics) (L : Nat) : Intrinsics :=
  { x with mults := L * x.mults, adds := L * x.adds, regs := L * x.regs, par := L * x.par, io := L * x.io }

theorem replicate_area (x : Intrinsics) (t : Tech) (L : Nat) : area (replicate x L) t = L * area x t := by
  simp only [area, replicate]; push_cast; grind

theorem replicate_cap (x : Intrinsics) (t : Tech) (L : Nat) : capIter (replicate x L) t = L * capIter x t := by
  simp only [capIter, replicate]; push_cast; grind

/-- **Replication alone does not save power**: at the same supply and sample rate, L times the capacitance is
    switched at 1/L of the clock (the saving of eq. 3.24 comes only from the lower supply, `scaled_power`). -/
theorem replicate_power (x : Intrinsics) (t : Tech) (V Ts : Rat) (L : Nat) (hL : L ≠ 0) :
    powerAt (replicate x L) t V Ts = powerAt x t V Ts := by
  simp only [powerAt, power, clockAt, replicate_cap]
  simp only [replicate]
  have : ((L : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  push_cast
  by_cases hp : ((x.par : Nat) : Rat) * Ts = 0
  · have : (L : Rat) * x.par * Ts = 0 := by grind
    grind
  · grind

/-- Replication multiplies the time budget L·T_s by L at the same critical path: the timing slack grows L times. -/
theorem replicate_slack (x : Intrinsics) (t : Tech) (V Ts : Rat) (L : Nat) :
    clockAt (replicate x L) Ts = L * clockAt x Ts ∧ cp (replicate x L) t V = cp x t V := by
  simp only [clockAt, replicate, cp, cp0]; push_cast; constructor <;> grind

/-- Pipelining / retiming as a map on intrinsics: ΔR more registers, a new critical path (cpM', cpA'). -/
def pipeline (x : Intrinsics) (dR cpM' cpA' : Nat) : Intrinsics := { x with regs := x.regs + dR, cpM := cpM', cpA := cpA' }

theorem pipeline_area (x : Intrinsics) (t : Tech) (dR a b : Nat) : area (pipeline x dR a b) t = area x t + t.AR * dR := by
  simp only [area, pipeline]; push_cast; grind

theorem pipeline_power (x : Intrinsics) (t : Tech) (dR a b : Nat) (V Ts : Rat) :
    powerAt (pipeline x dR a b) t V Ts = powerAt x t V Ts + power (t.CR * dR) V (1 / clockAt x Ts) := by
  simp only [powerAt, power, capIter, pipeline, clockAt]; push_cast; grind

/-! ### Supply scaling (book §3.4) -/

/-- **β² law**: at supply βV₀ the power at the same rate is β² times the power at V₀ (eqs. 3.12, 3.24). -/
theorem scaled_power (x : Intrinsics) (t : Tech) (β Ts : Rat) :
    powerAt x t (β * t.V0) Ts = β ^ 2 * powerAt x t t.V0 Ts := by
  simp only [powerAt]; exact power_pipelined _ _ _ _

/-- **Lowest supply that meets the rate.** With slack a = L·T_s / T_cp(V₀) and β the book's root of
    a(βV₀ − V_t)² = β(V₀ − V_t)² (`PowerFactor`, Lean PowerFactor.lean), the critical path at βV₀ equals the clock L·T_s:
    the circuit runs exactly at the required rate. -/
theorem beta_meets_rate (x : Intrinsics) (t : Tech) (Ts β : Rat) (h0 : t.V0 ≠ 0) (hcp : cp0 x t ≠ 0)
    (hβ : PowerFactor (clockAt x Ts / cp0 x t) t.V0 t.Vt β) : cp x t (β * t.V0) = clockAt x Ts := by
  obtain ⟨hp, hon⟩ := hβ
  simp only [betaPoly] at hp
  simp only [cp, delayFactor]
  have hb : β * t.V0 - t.Vt ≠ 0 := by grind
  have hb2 : (β * t.V0 - t.Vt) ^ 2 ≠ 0 := by grind
  have key : β * (t.V0 - t.Vt) ^ 2 = clockAt x Ts / cp0 x t * (β * t.V0 - t.Vt) ^ 2 := by grind
  have e : β * t.V0 * (t.V0 - t.Vt) ^ 2 / (t.V0 * (β * t.V0 - t.Vt) ^ 2) = clockAt x Ts / cp0 x t := by
    rw [show β * t.V0 * (t.V0 - t.Vt) ^ 2 = t.V0 * (β * (t.V0 - t.Vt) ^ 2) by grind, key]
    have : t.V0 * (β * t.V0 - t.Vt) ^ 2 ≠ 0 := by grind
    grind
  rw [e]; grind

/-! ### Objectives, Pareto dominance and the parametric cost -/

/-- Objective vector, every component minimised: power, sample period (1/throughput), area. -/
structure Obj where
  P : Rat
  T : Rat
  A : Rat
  deriving Repr, DecidableEq

def Obj.Le (a b : Obj) : Prop := a.P ≤ b.P ∧ a.T ≤ b.T ∧ a.A ≤ b.A

/-- a dominates b: no worse in every objective and strictly better in one. -/
def Dominates (a b : Obj) : Prop := a.Le b ∧ (a.P < b.P ∨ a.T < b.T ∨ a.A < b.A)

instance (a b : Obj) : Decidable (Dominates a b) := by unfold Dominates Obj.Le; infer_instance

/-- x is Pareto-optimal in the candidate list S under the objective map f. -/
def ParetoOptimal {α : Type} (S : List α) (f : α → Obj) (x : α) : Prop := x ∈ S ∧ ∀ y ∈ S, ¬ Dominates (f y) (f x)

/-- Weights of the parametric cost. -/
structure Weights where
  wP : Rat
  wT : Rat
  wA : Rat
  deriving Repr

def Weights.Pos (w : Weights) : Prop := 0 < w.wP ∧ 0 < w.wT ∧ 0 < w.wA

/-- The parametric cost J_w(o) = w_P·P + w_T·T + w_A·A. -/
def cost (w : Weights) (o : Obj) : Rat := w.wP * o.P + w.wT * o.T + w.wA * o.A

/-- Normalised cost J = w_P·P/P_ref + w_T·T/T_ref + w_A·A/A_ref: the plain cost with weights w/ref. -/
def costNorm (w : Weights) (ref : Obj) (o : Obj) : Rat := w.wP * (o.P / ref.P) + w.wT * (o.T / ref.T) + w.wA * (o.A / ref.A)

theorem costNorm_eq (w : Weights) (ref o : Obj) :
    costNorm w ref o = cost ⟨w.wP / ref.P, w.wT / ref.T, w.wA / ref.A⟩ o := by
  simp only [costNorm, cost]; grind

theorem Weights.Pos.norm {w : Weights} {ref : Obj} (hw : w.Pos) (hr : 0 < ref.P ∧ 0 < ref.T ∧ 0 < ref.A) :
    Weights.Pos ⟨w.wP / ref.P, w.wT / ref.T, w.wA / ref.A⟩ := by
  obtain ⟨a, b, c⟩ := hw; obtain ⟨d, e, f⟩ := hr
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Rat.div_def]
  · exact Rat.mul_pos a (Rat.inv_pos.2 d)
  · exact Rat.mul_pos b (Rat.inv_pos.2 e)
  · exact Rat.mul_pos c (Rat.inv_pos.2 f)

theorem dominates_irrefl (a : Obj) : ¬ Dominates a a := by
  intro ⟨_, h⟩; rcases h with h | h | h <;> exact Rat.lt_irrefl h

theorem dominates_trans {a b c : Obj} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c := by
  obtain ⟨⟨p1, t1, a1⟩, _⟩ := h1; obtain ⟨⟨p2, t2, a2⟩, s2⟩ := h2
  refine ⟨⟨Rat.le_trans p1 p2, Rat.le_trans t1 t2, Rat.le_trans a1 a2⟩, ?_⟩
  rcases s2 with s | s | s
  · exact Or.inl (by grind)
  · exact Or.inr (Or.inl (by grind))
  · exact Or.inr (Or.inr (by grind))

/-- **Dominance strictly lowers every positive-weight cost.** -/
theorem dominates_cost_lt {w : Weights} (hw : w.Pos) {a b : Obj} (h : Dominates a b) : cost w a < cost w b := by
  obtain ⟨wp, wt, wa⟩ := hw
  obtain ⟨⟨p, t, ar⟩, s⟩ := h
  have fp := Rat.mul_le_mul_of_nonneg_left p (Rat.le_of_lt wp)
  have ft := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt wt)
  have fa := Rat.mul_le_mul_of_nonneg_left ar (Rat.le_of_lt wa)
  simp only [cost]
  rcases s with s | s | s
  · have := Rat.mul_lt_mul_of_pos_left s wp; grind
  · have := Rat.mul_lt_mul_of_pos_left s wt; grind
  · have := Rat.mul_lt_mul_of_pos_left s wa; grind

/-- **Scalarisation theorem.** A minimiser of a positive-weight cost over S is Pareto-optimal in S. Apply it to a
    constraint-filtered list (e.g. only feasible designs, or area ≤ budget) for the ε-constraint method. -/
theorem weighted_min_pareto {α : Type} (S : List α) (f : α → Obj) (w : Weights) (hw : w.Pos) (x : α) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, cost w (f x) ≤ cost w (f y)) : ParetoOptimal S f x := by
  refine ⟨hx, fun y hy hd => ?_⟩
  have := dominates_cost_lt hw hd
  have := hmin y hy
  grind

/-- Every non-empty list has a cost minimiser. -/
theorem exists_min {α : Type} (g : α → Rat) : ∀ S : List α, S ≠ [] → ∃ x ∈ S, ∀ y ∈ S, g x ≤ g y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by intro y hy; simp at hy; subst hy; exact Rat.le_refl⟩
  | a :: b :: s, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min g (b :: s) (by simp)
    by_cases h : g a ≤ g m
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Rat.le_refl
      · exact Rat.le_trans h (hmin y hy)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Rat.le_of_lt (Rat.not_le.1 h)
      · exact hmin y hy

/-- **Every non-empty candidate set has a Pareto-optimal design** (the minimiser of any positive-weight cost). -/
theorem pareto_exists {α : Type} (S : List α) (f : α → Obj) (w : Weights) (hw : w.Pos) (hS : S ≠ []) :
    ∃ x, ParetoOptimal S f x := by
  obtain ⟨x, hx, hmin⟩ := exists_min (fun a => cost w (f a)) S hS
  exact ⟨x, weighted_min_pareto S f w hw x hx hmin⟩

/-- The objective vector of a design at supply V and required sample period Ts. -/
def objOf (t : Tech) (V Ts : Rat) (x : Intrinsics) : Obj := ⟨powerAt x t V Ts, Ts, area x t⟩

/-- Objective vector at the design's own fastest rate (sample period T_cp/L), at supply V₀: the
    performance-maximising view (no voltage scaling). -/
def objFastest (t : Tech) (x : Intrinsics) : Obj :=
  let Ts := cp0 x t / x.par
  ⟨powerAt x t t.V0 Ts, Ts, area x t⟩

/-! ### Target-independent PPA (the generic-graph stage)

  Before synthesis nothing about the target is known, so the objectives are the intrinsics themselves, every one
  minimised:
    area      (resources)       M, A, R, IO (word ports)
    power     (work per sample) M/L, A/L, R/L, IO/L       switched operations, registers and transfers per sample
    perf.     (time per sample) cpM/L, cpA/L               critical-path operations per sample
  `IntrLe x y` compares these ten numbers componentwise. `intrLe_sound`: if x is no worse than y here, then x is no
  worse in area, energy per sample, power at any required rate and sample period for EVERY later technology mapping
  (any T_M, T_A, C_*, A_* ≥ 0, any supply V, any T_s > 0). So a design discarded as dominated at the graph level
  can never win after synthesis in this model, and target characteristics can be added later without redoing the
  exploration. -/

/-- The ten target-independent objectives (all minimised). -/
def absObj (x : Intrinsics) : List Rat :=
  [x.mults, x.adds, x.regs, x.io, (x.mults : Rat) / x.par, (x.adds : Rat) / x.par, (x.regs : Rat) / x.par,
   (x.io : Rat) / x.par, (x.cpM : Rat) / x.par, (x.cpA : Rat) / x.par]

def absNames : List String :=
  ["mults", "adds", "regs", "io", "mults_per_sample", "adds_per_sample", "regs_per_sample", "io_per_sample",
   "cp_mults_per_sample", "cp_adds_per_sample"]

/-- x is no worse than y in every target-independent objective. -/
def IntrLe (x y : Intrinsics) : Prop := ∀ i, i < 10 → (absObj x).getD i 0 ≤ (absObj y).getD i 0

/-- Target-independent dominance: no worse everywhere and strictly better in one objective. -/
def IntrDominates (x y : Intrinsics) : Prop :=
  IntrLe x y ∧ ∃ i, i < 10 ∧ (absObj x).getD i 0 < (absObj y).getD i 0

instance (x y : Intrinsics) : Decidable (IntrLe x y) := by unfold IntrLe; infer_instance
instance (x y : Intrinsics) : Decidable (IntrDominates x y) := by unfold IntrDominates; infer_instance

theorem intrDominates_irrefl (x : Intrinsics) : ¬ IntrDominates x x := by
  intro ⟨_, i, _, h⟩; exact Rat.lt_irrefl h

/-- A technology mapping is admissible if every delay, capacitance and area coefficient is ≥ 0. -/
def Tech.Admissible (t : Tech) : Prop := t.Nonneg ∧ 0 ≤ t.TM ∧ 0 ≤ t.TA

private theorem lin4 (a b c d u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) (h3 : u₃ ≤ v₃) (h4 : u₄ ≤ v₄) :
    a * u₁ + b * u₂ + c * u₃ + d * u₄ ≤ a * v₁ + b * v₂ + c * v₃ + d * v₄ := by
  have f1 := Rat.mul_le_mul_of_nonneg_left h1 ha
  have f2 := Rat.mul_le_mul_of_nonneg_left h2 hb
  have f3 := Rat.mul_le_mul_of_nonneg_left h3 hc
  have f4 := Rat.mul_le_mul_of_nonneg_left h4 hd
  grind

/-- Energy per sample, expanded over the per-sample intrinsics. -/
theorem energyPerSample_expand (x : Intrinsics) (t : Tech) (V : Rat) (hL : x.par ≠ 0) :
    energyPerSample x t V = (t.CM * ((x.mults : Rat) / x.par) + t.CA * ((x.adds : Rat) / x.par) +
      t.CR * ((x.regs : Rat) / x.par) + t.CIO * ((x.io : Rat) / x.par)) * V ^ 2 := by
  simp only [energyPerSample, capIter]
  have : ((x.par : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  grind

/-- Sample period at V₀ (the design at its own maximum rate), over the per-sample critical-path operations. -/
theorem samplePeriod_expand (x : Intrinsics) (t : Tech) (hL : x.par ≠ 0) :
    cp0 x t / x.par = t.TM * ((x.cpM : Rat) / x.par) + t.TA * ((x.cpA : Rat) / x.par) := by
  simp only [cp0]
  have : ((x.par : Nat) : Rat) ≠ 0 := by exact_mod_cast hL
  grind

/-- **Soundness of the target-independent comparison.** If x is no worse than y in the ten intrinsic objectives,
    then for every admissible technology, supply V and required sample period T_s > 0, x is no worse in area,
    energy per sample, power at T_s, and fastest sample period. -/
theorem intrLe_sound (x y : Intrinsics) (hx : x.par ≠ 0) (hy : y.par ≠ 0) (h : IntrLe x y) (t : Tech)
    (ht : t.Admissible) (V Ts : Rat) (hT : 0 < Ts) :
    area x t ≤ area y t ∧ energyPerSample x t V ≤ energyPerSample y t V ∧ powerAt x t V Ts ≤ powerAt y t V Ts ∧
      cp0 x t / x.par ≤ cp0 y t / y.par := by
  obtain ⟨⟨c1, c2, c3, c4, a1, a2, a3, a4⟩, tm, ta⟩ := ht
  have g := fun i hi => h i hi
  have m := g 0 (by decide); have a := g 1 (by decide); have r := g 2 (by decide); have io := g 3 (by decide)
  have mL := g 4 (by decide); have aL := g 5 (by decide); have rL := g 6 (by decide); have ioL := g 7 (by decide)
  have cmL := g 8 (by decide); have caL := g 9 (by decide)
  simp only [absObj, List.getD_cons_zero, List.getD_cons_succ] at m a r io mL aL rL ioL cmL caL
  have eps : energyPerSample x t V ≤ energyPerSample y t V := by
    rw [energyPerSample_expand x t V hx, energyPerSample_expand y t V hy]
    have hv : 0 ≤ V ^ 2 := by
      rw [show V ^ 2 = V * V by grind]
      rcases (Rat.le_total : (0 : Rat) ≤ V ∨ V ≤ 0) with h0 | h0
      · exact Rat.mul_nonneg h0 h0
      · have h1 : 0 ≤ -V := by grind
        have := Rat.mul_nonneg h1 h1; grind
    exact Rat.mul_le_mul_of_nonneg_right (lin4 _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 mL aL rL ioL) hv
  refine ⟨?_, eps, ?_, ?_⟩
  · exact lin4 _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 a4 m a r io
  · rw [power_eq_energy_rate x t V Ts hx (by grind), power_eq_energy_rate y t V Ts hy (by grind)]
    have : 0 ≤ 1 / Ts := by
      have := Rat.inv_pos.2 hT; rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt this
    exact Rat.mul_le_mul_of_nonneg_right eps this
  · rw [samplePeriod_expand x t hx, samplePeriod_expand y t hy]
    have z : (0 : Rat) ≤ 0 := Rat.le_refl
    have := lin4 t.TM t.TA 0 0 _ _ 0 0 _ _ 0 0 tm ta z z cmL caL z z
    grind

/-! ### Generic (relative) model: only ratios of the technology matter

  Absolute capacitances, areas, delays and voltages cancel when a design is compared with a baseline design of the
  same function. Scaling every capacitance by k, every area by a, both delays by d and the voltages V₀, V_t, V by s
  leaves every ratio P/P_base, A/A_base, T/T_base unchanged. So the relative model needs only dimensionless ratios:
  T_M : T_A, C_M : C_A : C_R : C_IO, A_M : A_A : A_R : A_IO and V_t / V₀, plus β = V / V₀. These are still generic
  (no target): the book's own analysis (Examples 3.4.1–3.4.2) is in this form. -/

/-- Scale the technology: capacitances ×k, areas ×a, delays ×d, voltages ×s. -/
def Tech.scale (t : Tech) (k a d s : Rat) : Tech :=
  { TM := d * t.TM, TA := d * t.TA, CM := k * t.CM, CA := k * t.CA, CR := k * t.CR, CIO := k * t.CIO,
    AM := a * t.AM, AA := a * t.AA, AR := a * t.AR, AIO := a * t.AIO, V0 := s * t.V0, Vt := s * t.Vt }

theorem capIter_scale (x : Intrinsics) (t : Tech) (k a d s : Rat) : capIter x (t.scale k a d s) = k * capIter x t := by
  simp only [capIter, Tech.scale]; grind

theorem area_scale (x : Intrinsics) (t : Tech) (k a d s : Rat) : area x (t.scale k a d s) = a * area x t := by
  simp only [area, Tech.scale]; grind

theorem cp0_scale (x : Intrinsics) (t : Tech) (k a d s : Rat) : cp0 x (t.scale k a d s) = d * cp0 x t := by
  simp only [cp0, Tech.scale]; grind

/-- The delay factor depends only on V/V₀ and V_t/V₀. -/
theorem delayFactor_scale (t : Tech) (k a d s V : Rat) (hs : s ≠ 0) :
    delayFactor (t.scale k a d s) (s * V) = delayFactor t V := by
  simp only [delayFactor, Tech.scale]
  by_cases h : t.V0 * (V - t.Vt) ^ 2 = 0
  · have : s * t.V0 * (s * V - s * t.Vt) ^ 2 = 0 := by
      rw [show s * t.V0 * (s * V - s * t.Vt) ^ 2 = s ^ 3 * (t.V0 * (V - t.Vt) ^ 2) by grind, h]; grind
    grind
  · have h2 : s * t.V0 * (s * V - s * t.Vt) ^ 2 = s ^ 3 * (t.V0 * (V - t.Vt) ^ 2) := by grind
    have h3 : s * V * (s * t.V0 - s * t.Vt) ^ 2 = s ^ 3 * (V * (t.V0 - t.Vt) ^ 2) := by grind
    rw [h2, h3]
    have : s ^ 3 ≠ 0 := by grind
    grind

/-- Power scales by k·s² (capacitance ×k, voltage ×s). -/
theorem powerAt_scale (x : Intrinsics) (t : Tech) (k a d s V Ts : Rat) :
    powerAt x (t.scale k a d s) (s * V) Ts = k * s ^ 2 * powerAt x t V Ts := by
  simp only [powerAt, power, capIter_scale]; grind

/-- **Relative metrics are generic.** For two designs x (candidate) and b (baseline), the ratios of power, area and
    critical path do not change when the technology is scaled (k, a, d, s ≠ 0): only technology ratios matter. -/
theorem relative_invariant (x b : Intrinsics) (t : Tech) (k a d s V Ts : Rat) (hk : k ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : s ≠ 0) :
    powerAt x (t.scale k a d s) (s * V) Ts / powerAt b (t.scale k a d s) (s * V) Ts = powerAt x t V Ts / powerAt b t V Ts ∧
    area x (t.scale k a d s) / area b (t.scale k a d s) = area x t / area b t ∧
    cp0 x (t.scale k a d s) / cp0 b (t.scale k a d s) = cp0 x t / cp0 b t := by
  rw [powerAt_scale, powerAt_scale, area_scale, area_scale, cp0_scale, cp0_scale]
  have h1 : k * s ^ 2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · by_cases hb : powerAt b t V Ts = 0
    · simp only [hb, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    · grind
  · by_cases hb : area b t = 0
    · simp only [hb, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    · grind
  · by_cases hb : cp0 b t = 0
    · simp only [hb, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    · grind

/-! ### Examples (book numbers; exported by `lake exe dspkb-rules ppa` and checked against the Python evaluator) -/

/-- 3-tap FIR, direct form (Fig. 1.22(a)): 3 mult, 2 add, 2 delays, L = 1, 1 in + 1 out, CP = T_M + 2T_A. -/
def fir3 : Intrinsics := ⟨3, 2, 2, 1, 2, 1, 2⟩
/-- Transposed / pipelined 3-tap FIR: same operations, CP = T_M + T_A (Fig. 1.22(b), Fig. 3.4). -/
def fir3T : Intrinsics := ⟨3, 2, 2, 1, 2, 1, 1⟩
/-- 3-parallel 3-tap FIR (Fig. 3.10/3.11 model): 9 mult, 6 add, 2 block delays, L = 3, CP = T_M + 2T_A. -/
def fir3P3 : Intrinsics := ⟨9, 6, 2, 3, 6, 1, 2⟩
/-- Fig. 3.18(b) 2-parallel 4-tap (8 mult, 6 add, 5 delays) and (c) the 2-FFA (6 mult, 7 add, 4 delays). -/
def fig318b : Intrinsics := ⟨8, 6, 5, 2, 4, 1, 3⟩
def fig318c : Intrinsics := ⟨6, 7, 4, 2, 4, 1, 4⟩

/-- 4-tap FIR, direct form: 4 mult, 3 add, 3 delays, CP = T_M + 3T_A. -/
def fir4 : Intrinsics := ⟨4, 3, 3, 1, 2, 1, 3⟩

/-- Examples grouped by the function they implement (Pareto comparisons only make sense within a group). -/
def examples : List (String × String × Intrinsics) :=
  [("3-tap FIR", "direct", fir3), ("3-tap FIR", "transposed", fir3T), ("3-tap FIR", "3-parallel", fir3P3),
   ("3-tap FIR", "×3 replicated", replicate fir3 3),
   ("4-tap FIR", "direct", fir4), ("4-tap FIR", "Fig. 3.18(b) 2-parallel", fig318b),
   ("4-tap FIR", "Fig. 3.18(c) 2-FFA", fig318c)]

/-- The 3-parallel FIR shares its delay line: less area than three replicated filters (2432 vs 2496 cells, W = 16). -/
theorem fir3P3_area_W16 : area fir3P3 (Tech.word 16) = 2432 ∧ area (replicate fir3 3) (Tech.word 16) = 2496 := by
  simp only [area, fir3P3, replicate, fir3, Tech.word]; push_cast; constructor <;> grind
theorem replicate_fir3 : replicate fir3 3 = ⟨9, 6, 6, 3, 6, 1, 2⟩ := rfl

end DSP.PPA
