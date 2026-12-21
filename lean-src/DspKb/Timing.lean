/-
  Part 11: timing of a DFG: critical path, sample period, sampling frequency, effective critical path.
  Parhi Ch. 3, printed p. 63–64 [pdf 80–81]; critical path §1.4, p. 31–32 [48–49].

  Book, p. 31–32: "The critical path of a combinational logic circuit is defined as the longest path
  between inputs and outputs, where the length of a path is proportional to its computation time. DSP
  systems generally are implemented using sequential circuits, where the critical path is defined as the longest path between any two storage elements (or
  delay elements). The critical path computation time determines the minimum feasible clock period."
  Book, p. 63–64, for the 3-tap FIR of Fig. 3.1: "the critical path or the minimum time required for
  processing a new sample is limited by 1 multiply and 2 add times … the sample period (T_sample) is
  given by T_sample ≥ T_M + 2T_A (3.2). Therefore, the sampling frequency (f_sample) (also referred to as
  the throughput or the iteration rate) is given by f_sample ≤ 1/(T_M + 2T_A) (3.3). Note that the
  direct-form structure shown in Fig. 3.1 can only be used when (3.2) is satisfied. … In that case,
  the effective critical path can be reduced by using either pipelining or parallel processing."

  Formalization. Times are natural numbers of time units (u.t.).
  * A delay-free path is a list of nodes joined by edges with no delay (no register in between).
  * A clock period T is feasible when every delay-free path computes within T.
  * The critical path is the largest delay-free path time: feasible, and attained by some path.
    A path's ends are the book's: an input port or a register output at the start, an output port or a
    register input at the end. Every delay-free path counts, and I/O ports take 0 u.t., so a zero-time
    port can always be added at either end without changing the time (`CriticalPath.extend_head`,
    `extend_last`). Fig. 3.1's critical path is attained by the input-to-output path
    x(n) → × b(0) → adder chain → y(n) (`fig31_criticalPath_io`).
  * An architecture that produces L outputs per clock of period T_clk has sample period T_clk / L and
    sampling frequency L / T_clk. Rationals are avoided: "T_clk / L ≤ T_s" is written T_clk ≤ L·T_s,
    and a rate of s samples per u time units is "s/u".
  * The effective critical path of an L-parallel architecture with critical path T_c is T_c / L: the
    smallest sample period it supports. Pipelining lowers T_c, parallel processing raises L.
-/
import DspKb.DFG

namespace DSP
namespace DFG

/-! ### Delay-free paths and the critical path -/

/-- There is an edge u → v without delay (no register between u and v). -/
def ZeroEdge (g : DFG) (u v : Nat) : Prop := ∃ e ∈ g.edges, e.src = u ∧ e.dst = v ∧ e.delay = 0

/-- A delay-free path: consecutive nodes are joined by edges with no delay. -/
def DelayFreePath (g : DFG) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: p => g.ZeroEdge u v ∧ DelayFreePath g (v :: p)

/-- Computation time of a path: the sum of the execution times of its nodes. -/
def pathTime (g : DFG) (p : List Nat) : Nat := (p.map g.time).sum

/-- A clock period `T` is feasible: every delay-free path finishes within one clock (p. 32). -/
def ClockFeasible (g : DFG) (T : Nat) : Prop := ∀ p, g.DelayFreePath p → g.pathTime p ≤ T

/-- `T` is the critical-path time: it is feasible, and some delay-free path takes exactly `T`.
    So it is the minimum feasible clock period. -/
def CriticalPath (g : DFG) (T : Nat) : Prop :=
  g.ClockFeasible T ∧ ∃ p, g.DelayFreePath p ∧ g.pathTime p = T

theorem CriticalPath.min_clock {g : DFG} {T T' : Nat} (h : g.CriticalPath T) (h' : g.ClockFeasible T') : T ≤ T' := by
  obtain ⟨_, p, hp, rfl⟩ := h; exact h' p hp

/-- The critical path is unique. -/
theorem CriticalPath.unique {g : DFG} {T T' : Nat} (h : g.CriticalPath T) (h' : g.CriticalPath T') : T = T' :=
  Nat.le_antisymm (h.min_clock h'.1) (h'.min_clock h.1)

/-- Every period at least the critical path is feasible. -/
theorem CriticalPath.feasible_iff {g : DFG} {T : Nat} (h : g.CriticalPath T) (T' : Nat) : g.ClockFeasible T' ↔ T ≤ T' :=
  ⟨h.min_clock, fun hle p hp => Nat.le_trans (h.1 p hp) hle⟩

/-- Adding a node of time 0 in front of a path does not change its time (an input port). -/
theorem pathTime_cons_zero (g : DFG) {u : Nat} (p : List Nat) (hu : g.time u = 0) :
    g.pathTime (u :: p) = g.pathTime p := by
  simp [pathTime, hu]

/-- Adding a node of time 0 at the end of a path does not change its time (an output port). -/
theorem pathTime_append_zero (g : DFG) {v : Nat} (p : List Nat) (hv : g.time v = 0) :
    g.pathTime (p ++ [v]) = g.pathTime p := by
  simp [pathTime, hv]

/-- A delay-free path extended at its end by a delay-free edge is a delay-free path. -/
theorem DelayFreePath.snoc (g : DFG) : ∀ (p : List Nat) (u v : Nat),
    g.DelayFreePath (p ++ [u]) → g.ZeroEdge u v → g.DelayFreePath (p ++ [u, v])
  | [], _, _, _, huv => ⟨huv, trivial⟩
  | [_], _, _, h, huv => ⟨h.1, huv, trivial⟩
  | _ :: b :: p, u, v, h, huv => ⟨h.1, DelayFreePath.snoc g (b :: p) u v h.2 huv⟩

/-- **I/O ends (p. 31–32).** A critical-path witness `u :: p` stays one when a zero-time node `x`
    feeding `u` without delay (an input port) is put in front: the path from x(n) has the same time. -/
theorem CriticalPath.extend_head {g : DFG} {T x u : Nat} {p : List Nat} (h : g.DelayFreePath (u :: p))
    (ht : g.pathTime (u :: p) = T) (hx : g.time x = 0) (hxu : g.ZeroEdge x u) :
    g.DelayFreePath (x :: u :: p) ∧ g.pathTime (x :: u :: p) = T :=
  ⟨⟨hxu, h⟩, by rw [pathTime_cons_zero g _ hx, ht]⟩

/-- **I/O ends (p. 31–32).** A critical-path witness `p ++ [u]` stays one when a zero-time node `y`
    fed by `u` without delay (an output port) is added at the end: the path to y(n) has the same time. -/
theorem CriticalPath.extend_last {g : DFG} {T u y : Nat} {p : List Nat} (h : g.DelayFreePath (p ++ [u]))
    (ht : g.pathTime (p ++ [u]) = T) (hy : g.time y = 0) (huy : g.ZeroEdge u y) :
    g.DelayFreePath (p ++ [u, y]) ∧ g.pathTime (p ++ [u, y]) = T := by
  refine ⟨DelayFreePath.snoc g p u y h huy, ?_⟩
  have : p ++ [u, y] = (p ++ [u]) ++ [y] := by simp
  rw [this, pathTime_append_zero g _ hy, ht]

/-- **Arrival-time bound.** If `arr v ≥ time v` for every node, `arr v ≥ arr u + time v` along every
    delay-free edge u → v, and `arr v ≤ B` everywhere, then every delay-free path takes at most `B`.
    (`arr v` bounds when the result of `v` is ready after a clock edge.) -/
theorem clockFeasible_of_arrival (g : DFG) (arr : Nat → Nat) (B : Nat) (h0 : ∀ v, g.time v ≤ arr v)
    (h1 : ∀ u v, g.ZeroEdge u v → arr u + g.time v ≤ arr v) (hB : ∀ v, arr v ≤ B) : g.ClockFeasible B := by
  have key : ∀ (p : List Nat) (u : Nat), g.DelayFreePath (u :: p) → arr u - g.time u + g.pathTime (u :: p) ≤ B := by
    intro p
    induction p with
    | nil => intro u _; have := h0 u; have := hB u; simp [pathTime]; omega
    | cons v q ih =>
      intro u hp
      obtain ⟨huv, hq⟩ := hp
      have := ih v hq; have := h1 u v huv; have := h0 u; have := h0 v
      simp only [pathTime, List.map_cons, List.sum_cons] at *
      omega
  intro p hp
  cases p with
  | nil => simp [pathTime]
  | cons u q => have := key q u hp; omega

/-! ### Sample period, sampling frequency, effective critical path -/

/-- An architecture producing `L` outputs per clock period `Tclk` supports the sample period `Ts`
    when `Tclk / L ≤ Ts` (eq. 3.2 for L = 1; T_sample = T_clk / L for parallel systems, §3.3). -/
def SupportsSamplePeriod (g : DFG) (L Ts : Nat) : Prop := ∃ Tclk, g.ClockFeasible Tclk ∧ Tclk ≤ L * Ts

/-- It supports the sampling frequency of `s` samples per `u` time units when `s/u ≤ L/T_clk`
    for a feasible clock (eq. 3.3: f_sample ≤ 1/(T_M + 2T_A) for Fig. 3.1). -/
def SupportsRate (g : DFG) (L s u : Nat) : Prop := ∃ Tclk, g.ClockFeasible Tclk ∧ s * Tclk ≤ L * u

/-- (3.2) ⇔ (3.3): a sample period `Ts` is supported exactly when the rate 1/Ts is. -/
theorem supportsSamplePeriod_iff_rate (g : DFG) (L Ts : Nat) : g.SupportsSamplePeriod L Ts ↔ g.SupportsRate L 1 Ts := by
  simp [SupportsSamplePeriod, SupportsRate]

/-- **Effective critical path.** With critical path `Tc` and `L` outputs per clock, the supported sample
    periods are exactly those with `Tc / L ≤ Ts` (`Tc ≤ L·Ts`): the effective critical path is `Tc / L`. -/
theorem supportsSamplePeriod_iff {g : DFG} {Tc : Nat} (h : g.CriticalPath Tc) (L Ts : Nat) :
    g.SupportsSamplePeriod L Ts ↔ Tc ≤ L * Ts := by
  constructor
  · rintro ⟨T, hT, hle⟩; exact Nat.le_trans (h.min_clock hT) hle
  · intro hle; exact ⟨Tc, h.1, hle⟩

/-- **Effective critical path** `Tc / L` of an architecture that has critical path `Tc` and produces `L`
    outputs per clock (p. 64; §3.3). Kept as the pair (Tc, L) so no rationals are needed:
    `EffectiveCriticalPath g L Tc` says the effective critical path is `Tc / L`. -/
def EffectiveCriticalPath (g : DFG) (L Tc : Nat) : Prop := 0 < L ∧ g.CriticalPath Tc

/-- The effective critical path is the smallest supported sample period: `Ts` is supported iff
    `Tc / L ≤ Ts`. -/
theorem EffectiveCriticalPath.supports_iff {g : DFG} {L Tc : Nat} (h : g.EffectiveCriticalPath L Tc) (Ts : Nat) :
    g.SupportsSamplePeriod L Ts ↔ Tc ≤ L * Ts := supportsSamplePeriod_iff h.2 L Ts

/-- Two architectures with effective critical paths `Tc/L` and `Tc'/L'` support the same sample periods
    when `Tc·L' = Tc'·L` (equal fractions); e.g. pipelining (T_A / 1) and 2-parallel (2T_A / 2), Fig. 3.2. -/
theorem EffectiveCriticalPath.same_rate {g g' : DFG} {L L' Tc Tc' : Nat} (h : g.EffectiveCriticalPath L Tc)
    (h' : g'.EffectiveCriticalPath L' Tc') (heq : Tc * L' = Tc' * L) (Ts : Nat) :
    g.SupportsSamplePeriod L Ts ↔ g'.SupportsSamplePeriod L' Ts := by
  rw [h.supports_iff, h'.supports_iff]
  have hL := h.1; have hL' := h'.1
  constructor
  · intro hle
    have : Tc' * L ≤ L' * Ts * L := by
      rw [← heq, Nat.mul_comm L' Ts, Nat.mul_assoc, Nat.mul_comm L' L, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right L' (by rw [Nat.mul_comm Ts L]; exact hle)
    exact Nat.le_of_mul_le_mul_right this hL
  · intro hle
    have : Tc * L' ≤ L * Ts * L' := by
      rw [heq, Nat.mul_comm L Ts, Nat.mul_assoc, Nat.mul_comm L L', ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right L (by rw [Nat.mul_comm Ts L']; exact hle)
    exact Nat.le_of_mul_le_mul_right this hL'

/-! ### Fig. 3.1: the direct-form M-tap FIR filter -/

/-- DFG of the direct-form M-tap FIR filter of Fig. 3.1 (and Fig. 1.24a) with multiplication time `tM`
    and addition time `tA`. Nodes: 0 = input x (time 0); 1 + k = multiplier b(k) (tM), k < M;
    1 + M + k = adder A_k (tA), 1 ≤ k < M (node 1 + M is unused). Edges: x → m_k with k delays (the
    delay line), m_0 → A_1, m_k → A_k, A_k → A_{k+1}, all without delay. Output: A_{M−1} = node 2M. -/
def fig31 (M tM tA : Nat) : DFG :=
  { numNodes := 2 * M + 1,
    time := fun v => if v = 0 then 0 else if v ≤ M then tM else if M + 2 ≤ v ∧ v ≤ 2 * M then tA else 0,
    edges := (List.range M).map (fun k => ({ src := 0, dst := 1 + k, delay := k } : DFGEdge))
             ++ [{ src := 1, dst := M + 2, delay := 0 }]
             ++ (List.range (M - 1)).map (fun k => ({ src := k + 2, dst := M + k + 2, delay := 0 } : DFGEdge))
             ++ (List.range (M - 2)).map (fun k => ({ src := M + k + 2, dst := M + k + 3, delay := 0 } : DFGEdge)) }

/-- Arrival times in Fig. 3.1: x at 0, every multiplier at T_M, adder A_k at T_M + k·T_A. -/
def fig31Arr (M tM tA : Nat) (v : Nat) : Nat :=
  if v = 0 then 0 else if v ≤ M then tM else if M + 2 ≤ v ∧ v ≤ 2 * M then tM + (v - (M + 1)) * tA else 0

theorem fig31_time_mul (M tM tA v : Nat) (h1 : 1 ≤ v) (h2 : v ≤ M) : (fig31 M tM tA).time v = tM := by
  simp [fig31, show v ≠ 0 by omega, h2]
theorem fig31_time_add (M tM tA v : Nat) (h1 : M + 2 ≤ v) (h2 : v ≤ 2 * M) : (fig31 M tM tA).time v = tA := by
  simp [fig31, show v ≠ 0 by omega, show ¬ v ≤ M by omega, h1, h2]
theorem fig31_arr_mul (M tM tA v : Nat) (h1 : 1 ≤ v) (h2 : v ≤ M) : fig31Arr M tM tA v = tM := by
  simp [fig31Arr, show v ≠ 0 by omega, h2]
theorem fig31_arr_add (M tM tA v : Nat) (h1 : M + 2 ≤ v) (h2 : v ≤ 2 * M) :
    fig31Arr M tM tA v = tM + (v - (M + 1)) * tA := by
  simp [fig31Arr, show v ≠ 0 by omega, show ¬ v ≤ M by omega, h1, h2]
theorem fig31_other (M tM tA v : Nat) (h : v = 0 ∨ v = M + 1 ∨ 2 * M < v) :
    (fig31 M tM tA).time v = 0 ∧ fig31Arr M tM tA v = 0 := by
  rcases h with rfl | rfl | h
  · simp [fig31, fig31Arr]
  · simp [fig31, fig31Arr, show ¬ M + 1 ≤ M by omega]
  · simp [fig31, fig31Arr, show v ≠ 0 by omega, show ¬ v ≤ M by omega, show ¬ v ≤ 2 * M by omega]

theorem fig31_zeroEdge (M tM tA u v : Nat) (h : (fig31 M tM tA).ZeroEdge u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = M + 2) ∨ (2 ≤ u ∧ u ≤ M ∧ v = u + M) ∨
    (M + 2 ≤ u ∧ v = u + 1 ∧ v ≤ 2 * M) := by
  obtain ⟨e, he, rfl, rfl, hd⟩ := h
  simp [fig31] at he
  rcases he with ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp at hd ⊢ <;> omega

theorem fig31_clockFeasible (M tM tA : Nat) (hM : 2 ≤ M) : (fig31 M tM tA).ClockFeasible (tM + (M - 1) * tA) := by
  apply clockFeasible_of_arrival _ (fig31Arr M tM tA)
  · intro v
    by_cases a : 1 ≤ v ∧ v ≤ M
    · rw [fig31_time_mul _ _ _ _ a.1 a.2, fig31_arr_mul _ _ _ _ a.1 a.2]; exact Nat.le_refl _
    by_cases b : M + 2 ≤ v ∧ v ≤ 2 * M
    · rw [fig31_time_add _ _ _ _ b.1 b.2, fig31_arr_add _ _ _ _ b.1 b.2]
      have := Nat.le_mul_of_pos_left tA (show 0 < v - (M + 1) by omega); omega
    · have := fig31_other M tM tA v (by omega); omega
  · intro u v huv
    rcases fig31_zeroEdge M tM tA u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl, h2⟩
    · rw [(fig31_other M tM tA 0 (by omega)).2, fig31_time_mul _ _ _ _ (by omega) (by omega), fig31_arr_mul _ _ _ _ (by omega) (by omega)]; omega
    · rw [fig31_arr_mul _ _ _ _ (by omega) (by omega), fig31_time_add _ _ _ _ (by omega) (by omega),
          fig31_arr_add _ _ _ _ (by omega) (by omega), show M + 2 - (M + 1) = 1 by omega, Nat.one_mul]
      exact Nat.le_refl _
    · rw [fig31_arr_mul _ _ _ _ (by omega) h2, fig31_time_add _ _ _ _ (by omega) (by omega),
          fig31_arr_add _ _ _ _ (by omega) (by omega)]
      have := Nat.le_mul_of_pos_left tA (show 0 < u + M - (M + 1) by omega); omega
    · rw [fig31_arr_add _ _ _ _ h1 (by omega), fig31_time_add _ _ _ _ (by omega) h2,
          fig31_arr_add _ _ _ _ (by omega) h2, show u + 1 - (M + 1) = (u - (M + 1)) + 1 by omega, Nat.add_mul]; omega
  · intro v
    by_cases a : 1 ≤ v ∧ v ≤ M
    · rw [fig31_arr_mul _ _ _ _ a.1 a.2]; omega
    by_cases b : M + 2 ≤ v ∧ v ≤ 2 * M
    · rw [fig31_arr_add _ _ _ _ b.1 b.2]
      have := Nat.mul_le_mul_right tA (show v - (M + 1) ≤ M - 1 by omega); omega
    · rw [(fig31_other M tM tA v (by omega)).2]; omega

/-- The adder chain m_0 → A_1 → A_2 → … → A_{M−1} is a delay-free path. -/
theorem fig31_chain (M tM tA : Nat) (hM : 2 ≤ M) :
    ∀ n u s, (0 < n → (fig31 M tM tA).ZeroEdge u s) → M + 2 ≤ s → s + n ≤ 2 * M + 1 →
      (fig31 M tM tA).DelayFreePath (u :: List.range' s n) := by
  intro n
  induction n with
  | zero => intro u s _ _ _; simp [DelayFreePath]
  | succ n ih =>
    intro u s hu hs hn
    simp only [List.range'_succ, DelayFreePath]
    refine ⟨hu (by omega), ih s (s + 1) (fun _ => ?_) (by omega) (by omega)⟩
    refine ⟨{ src := M + (s - M - 2) + 2, dst := M + (s - M - 2) + 3, delay := 0 }, ?_, by simp; omega, by simp; omega, rfl⟩
    simp only [fig31]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s - M - 2, List.mem_range.mpr (by omega), rfl⟩)

theorem fig31_sum_adders (M tM tA : Nat) : ∀ n s, M + 2 ≤ s → s + n ≤ 2 * M + 1 →
    (fig31 M tM tA).pathTime (List.range' s n) = n * tA := by
  intro n
  induction n with
  | zero => intro s _ _; simp [pathTime]
  | succ n ih =>
    intro s h1 h2
    have := ih (s + 1) (by omega) (by omega)
    simp only [pathTime, List.range'_succ, List.map_cons, List.sum_cons] at *
    rw [this, fig31_time_add _ _ _ _ h1 (by omega), Nat.succ_mul]; omega

/-- **The critical path of Fig. 3.1 is T_M + (M − 1)·T_A** for every M ≥ 2: the multiplier b(0)
    followed by the whole adder chain. For M = 3 this is the book's T_M + 2T_A (p. 63–64). -/
theorem fig31_criticalPath (M tM tA : Nat) (hM : 2 ≤ M) :
    (fig31 M tM tA).CriticalPath (tM + (M - 1) * tA) := by
  refine ⟨fig31_clockFeasible M tM tA hM, 1 :: List.range' (M + 2) (M - 1), ?_, ?_⟩
  · apply fig31_chain M tM tA hM (M - 1) 1 (M + 2) _ (by omega) (by omega)
    intro _
    exact ⟨{ src := 1, dst := M + 2, delay := 0 }, by simp [fig31], rfl, rfl, rfl⟩
  · have := fig31_sum_adders M tM tA (M - 1) (M + 2) (by omega) (by omega)
    simp only [pathTime, List.map_cons, List.sum_cons] at *
    rw [this, fig31_time_mul _ _ _ _ (by omega) (by omega)]

/-- **The critical path of Fig. 3.1 runs from the input to the output** (p. 31–32: between inputs and
    outputs): x(n) (node 0, 0 u.t.) → × b(0) → A_1 → … → A_{M−1} (the output y(n)) is delay-free and
    takes exactly the critical-path time T_M + (M − 1)·T_A. -/
theorem fig31_criticalPath_io (M tM tA : Nat) (hM : 2 ≤ M) :
    (fig31 M tM tA).time 0 = 0 ∧
    (fig31 M tM tA).DelayFreePath (0 :: 1 :: List.range' (M + 2) (M - 1)) ∧
    (fig31 M tM tA).pathTime (0 :: 1 :: List.range' (M + 2) (M - 1)) = tM + (M - 1) * tA := by
  have hx : (fig31 M tM tA).time 0 = 0 := by simp [fig31]
  have h01 : (fig31 M tM tA).ZeroEdge 0 1 :=
    ⟨{ src := 0, dst := 1, delay := 0 }, by
      simp only [fig31]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨0, ?_, rfl⟩)))
      exact List.mem_range.mpr (by omega),
      rfl, rfl, rfl⟩
  have hd : (fig31 M tM tA).DelayFreePath (1 :: List.range' (M + 2) (M - 1)) := by
    apply fig31_chain M tM tA hM (M - 1) 1 (M + 2) _ (by omega) (by omega)
    intro _
    exact ⟨{ src := 1, dst := M + 2, delay := 0 }, by simp [fig31], rfl, rfl, rfl⟩
  have ht : (fig31 M tM tA).pathTime (1 :: List.range' (M + 2) (M - 1)) = tM + (M - 1) * tA := by
    have := fig31_sum_adders M tM tA (M - 1) (M + 2) (by omega) (by omega)
    simp only [pathTime, List.map_cons, List.sum_cons] at *
    rw [this, fig31_time_mul _ _ _ _ (by omega) (by omega)]
  have := CriticalPath.extend_head hd ht hx h01
  exact ⟨hx, this.1, this.2⟩

/-- **Eq. (3.2)**: the direct form of Fig. 3.1 (one output per clock) can be used for the sample period
    `Ts` exactly when T_sample ≥ T_M + (M − 1)·T_A. -/
theorem fig31_samplePeriod (M tM tA Ts : Nat) (hM : 2 ≤ M) :
    (fig31 M tM tA).SupportsSamplePeriod 1 Ts ↔ tM + (M - 1) * tA ≤ Ts := by
  rw [supportsSamplePeriod_iff (fig31_criticalPath M tM tA hM), Nat.one_mul]

/-- **Eq. (3.3)**: equivalently f_sample = 1/T_sample ≤ 1/(T_M + (M − 1)·T_A). -/
theorem fig31_rate (M tM tA Ts : Nat) (hM : 2 ≤ M) :
    (fig31 M tM tA).SupportsRate 1 1 Ts ↔ tM + (M - 1) * tA ≤ Ts := by
  rw [← supportsSamplePeriod_iff_rate, fig31_samplePeriod M tM tA Ts hM]

/-- The book's 3-tap case: T_sample ≥ T_M + 2T_A. -/
theorem fig31_three_tap (tM tA Ts : Nat) :
    (fig31 3 tM tA).SupportsSamplePeriod 1 Ts ↔ tM + 2 * tA ≤ Ts :=
  fig31_samplePeriod 3 tM tA Ts (by decide)

/-! ### Fig. 3.2: pipelining vs. parallel processing (p. 64 [pdf 81])

  Book: "(a) A datapath. (b) The 2-level pipelined structure of (a). (c) The 2-level parallel processing
  structure of (a)." In (a) two adders A₁ → A₂ sit between registers: critical path 2T_A. In (b) a
  register is placed between them: critical path T_A, one sample per clock. In (c) the datapath is
  duplicated: critical path stays 2T_A but two samples are produced per clock. Both (b) and (c) reach the
  effective critical path T_A. -/

/-- `n` adders (nodes 0..n−1, time `tA`) with the given edges. -/
def addersDFG (n tA : Nat) (edges : List DFGEdge) : DFG :=
  { numNodes := n, time := fun v => if v < n then tA else 0, edges := edges }

/-- Fig. 3.2(a): A₁ → A₂ with no register. -/
def fig32a (tA : Nat) : DFG := addersDFG 2 tA [{ src := 0, dst := 1, delay := 0 }]
/-- Fig. 3.2(b): A₁ → D → A₂ (2-level pipelined). -/
def fig32b (tA : Nat) : DFG := addersDFG 2 tA [{ src := 0, dst := 1, delay := 1 }]
/-- Fig. 3.2(c): two copies of (a) (2-level parallel). -/
def fig32c (tA : Nat) : DFG :=
  addersDFG 4 tA [{ src := 0, dst := 1, delay := 0 }, { src := 2, dst := 3, delay := 0 }]

theorem fig32a_criticalPath (tA : Nat) : (fig32a tA).CriticalPath (2 * tA) := by
  refine ⟨clockFeasible_of_arrival _ (fun v => if v = 1 then 2 * tA else tA) (2 * tA) ?_ ?_ ?_, [0, 1], ?_, ?_⟩
  · intro v; simp only [fig32a, addersDFG]; split <;> split <;> omega
  · rintro u v ⟨e, he, rfl, rfl, hd⟩
    simp [fig32a, addersDFG] at he; subst he; simp [fig32a, addersDFG]; omega
  · intro v; dsimp only; split <;> omega
  · exact ⟨⟨_, List.mem_singleton_self _, rfl, rfl, rfl⟩, trivial⟩
  · simp [pathTime, fig32a, addersDFG]; omega

theorem fig32b_criticalPath (tA : Nat) : (fig32b tA).CriticalPath tA := by
  refine ⟨clockFeasible_of_arrival _ (fun _ => tA) tA ?_ ?_ ?_, [0], trivial, ?_⟩
  · intro v; simp only [fig32b, addersDFG]; split <;> omega
  · rintro u v ⟨e, he, rfl, rfl, hd⟩
    simp [fig32b, addersDFG] at he; subst he; simp at hd
  · intro v; exact Nat.le_refl _
  · simp [pathTime, fig32b, addersDFG]

theorem fig32c_criticalPath (tA : Nat) : (fig32c tA).CriticalPath (2 * tA) := by
  refine ⟨clockFeasible_of_arrival _ (fun v => if v = 1 ∨ v = 3 then 2 * tA else tA) (2 * tA) ?_ ?_ ?_, [0, 1], ?_, ?_⟩
  · intro v; simp only [fig32c, addersDFG]; split <;> split <;> omega
  · rintro u v ⟨e, he, rfl, rfl, hd⟩
    simp [fig32c, addersDFG] at he
    rcases he with rfl | rfl <;> simp [fig32c, addersDFG] <;> omega
  · intro v; dsimp only; split <;> omega
  · exact ⟨⟨{ src := 0, dst := 1, delay := 0 }, by simp [fig32c, addersDFG], rfl, rfl, rfl⟩, trivial⟩
  · simp [pathTime, fig32c, addersDFG]; omega

/-- Fig. 3.2(a): effective critical path 2T_A (one sample per clock). -/
theorem fig32a_effective (tA : Nat) : (fig32a tA).EffectiveCriticalPath 1 (2 * tA) := ⟨by decide, fig32a_criticalPath tA⟩
/-- Fig. 3.2(b), pipelining: effective critical path T_A / 1. -/
theorem fig32b_effective (tA : Nat) : (fig32b tA).EffectiveCriticalPath 1 tA := ⟨by decide, fig32b_criticalPath tA⟩
/-- Fig. 3.2(c), parallel processing: effective critical path 2T_A / 2 = T_A. -/
theorem fig32c_effective (tA : Nat) : (fig32c tA).EffectiveCriticalPath 2 (2 * tA) := ⟨by decide, fig32c_criticalPath tA⟩

/-- The datapath alone needs T_sample ≥ 2T_A. -/
theorem fig32a_samplePeriod (tA Ts : Nat) : (fig32a tA).SupportsSamplePeriod 1 Ts ↔ 2 * tA ≤ Ts := by
  rw [(fig32a_effective tA).supports_iff]; omega
/-- Pipelining reaches T_sample ≥ T_A. -/
theorem fig32b_samplePeriod (tA Ts : Nat) : (fig32b tA).SupportsSamplePeriod 1 Ts ↔ tA ≤ Ts := by
  rw [(fig32b_effective tA).supports_iff]; omega
/-- Parallel processing also reaches T_sample ≥ T_A, with a clock of 2T_A. -/
theorem fig32c_samplePeriod (tA Ts : Nat) : (fig32c tA).SupportsSamplePeriod 2 Ts ↔ tA ≤ Ts := by
  rw [(fig32c_effective tA).supports_iff]; omega
/-- **Fig. 3.2**: pipelining and 2-parallel processing support exactly the same sample periods. -/
theorem fig32_pipeline_eq_parallel (tA Ts : Nat) :
    (fig32b tA).SupportsSamplePeriod 1 Ts ↔ (fig32c tA).SupportsSamplePeriod 2 Ts :=
  (fig32b_effective tA).same_rate (fig32c_effective tA) (by rw [Nat.mul_comm 2 tA, Nat.mul_one]) Ts

end DFG
end DSP
