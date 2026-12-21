/-
  Part 14: parallel (block) processing: SISO → L-parallel MIMO. Parhi §3.3, printed p. 69–73 [pdf 86–90].

  Book, p. 70: "To obtain a parallel processing structure, the SISO system must be converted into a MIMO
  (multiple-input multiple-output) system. … y(3k) = ax(3k) + bx(3k − 1) + cx(3k − 2), y(3k+1) = …,
  y(3k+2) = … (3.5). Here k denotes the clock cycle. … the number of inputs processed in a clock cycle is
  referred to as the block size. Because of the MIMO structure, placing a latch at any line produces an
  effective delay of L clock cycles at the sample rate. Each delay element is referred to as a block delay
  (also referred to as L-slow)." p. 70–71: "the critical path of the block or parallel processing system has
  remained unchanged and the clock period must satisfy T_clk ≥ T_M + 2T_A (3.6). But since 3 samples are
  processed in 1 clock cycle instead of 3, the iteration period is T_iter = T_sample = T_clk/3 (3.7)."
  Fig. 3.11–3.13: serial-to-parallel and parallel-to-serial converters.

  Formalization.
  * `toBlocks L x i k = x(Lk + i)`: serial-to-parallel (phase i of block k); `fromBlocks L Y n = Y (n mod L) (n / L)`:
    parallel-to-serial. They are inverse (`fromBlocks_toBlocks`, `toBlocks_fromBlocks`).
  * Every SISO system S becomes an L-input L-output system `blocked L S` with P2S ∘ blocked ∘ S2P = S
    (`blocked_correct`): trivial, but it is the specification.
  * For the M-tap FIR the MIMO system is realizable at the block rate with only block delays:
    `blockFIR b L` computes output phase i as Σ_j b(j) · (z_B^{-D(i,j)} X_{p(i,j)})(k), where the block
    delay D(i,j) = ⌈(j − i)/L⌉ and the input phase p(i,j) = i + L·D(i,j) − j (`blockFIR_correct`, for
    every L ≥ 1, every coefficient list and every input).
  * Bounds: L·M multiplications and L·(M − 1) additions per clock, i.e. M and M − 1 per sample (unchanged);
    every block delay is at most ⌈(M − 1)/L⌉ (`blockDelay_le`); T_sample = T_clk / L (eq. 3.7, via
    `EffectiveCriticalPath` with this L); worked example Fig. 3.10.
-/
import DspKb.FIR
import DspKb.Cutset

namespace DSP

/-! ### Serial-to-parallel and parallel-to-serial -/

/-- Serial-to-parallel converter (Fig. 3.12): phase `i` of block `k` is `x(L·k + i)`. -/
def toBlocks {α : Type} (L : Nat) (x : Signal α) (i : Nat) : Signal α := fun k => x (L * k + i)

/-- Parallel-to-serial converter (Fig. 3.13): sample `n` is phase `n mod L` of block `n / L`. -/
def fromBlocks {α : Type} (L : Nat) (Y : Nat → Signal α) : Signal α := fun n => Y (n % L) (n / L)

theorem fromBlocks_toBlocks {α : Type} (L : Nat) (_hL : 0 < L) (x : Signal α) : fromBlocks L (toBlocks L x) = x := by
  funext n; simp only [fromBlocks, toBlocks]; rw [Nat.div_add_mod]

theorem toBlocks_fromBlocks {α : Type} (L : Nat) (Y : Nat → Signal α) (i k : Nat) (hi : i < L) :
    toBlocks L (fromBlocks L Y) i k = Y i k := by
  simp only [toBlocks, fromBlocks]
  have h1 : (L * k + i) % L = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h2 : (L * k + i) / L = k := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [h1, h2]

/-- Any SISO system as an L-input, L-output (block) system: the specification of parallel processing. -/
def blocked {α : Type} (L : Nat) (S : System α) (X : Nat → Signal α) : Nat → Signal α :=
  toBlocks L (S (fromBlocks L X))

/-- **SISO → MIMO is exact** (Fig. 3.9, 3.11): serial-to-parallel, the block system, then
    parallel-to-serial, is the original system, for every L ≥ 1. -/
theorem blocked_correct {α : Type} (L : Nat) (hL : 0 < L) (S : System α) (x : Signal α) :
    fromBlocks L (blocked L S (toBlocks L x)) = S x := by
  simp only [blocked]
  rw [fromBlocks_toBlocks L hL, fromBlocks_toBlocks L hL]

/-! ### The L-parallel FIR: only block delays -/

/-- Block delay of tap `j` for output phase `i`: ⌈(j − i)/L⌉ (0 when j ≤ i). -/
def blockDelay (L i j : Nat) : Nat := (j + L - 1 - i) / L
/-- Input phase used by tap `j` of output phase `i`. -/
def inPhase (L i j : Nat) : Nat := i + L * blockDelay L i j - j

/-- The L-parallel FIR (Fig. 3.10 for L = 3, M = 3): output phase `i` at clock `k`. It reads block inputs
    only, through block delays `z_B^{-D}` (`delay` at the block rate). -/
def blockFIR (b : List Int) (L : Nat) (X : Nat → Signal Int) (i : Nat) : Signal Int :=
  fun k => sumTo b.length (fun j => coeffs b j * delay (blockDelay L i j) (X (inPhase L i j)) k)

theorem blockDelay_spec (L i j : Nat) (hL : 0 < L) (hi : i < L) :
    j ≤ i + L * blockDelay L i j ∧ i + L * blockDelay L i j < j + L := by
  have hdm := Nat.div_add_mod (j + L - 1 - i) L
  have hr := Nat.mod_lt (j + L - 1 - i) hL
  simp only [blockDelay]
  generalize L * ((j + L - 1 - i) / L) = A at hdm ⊢
  omega

theorem inPhase_lt (L i j : Nat) (hL : 0 < L) (hi : i < L) : inPhase L i j < L := by
  have := blockDelay_spec L i j hL hi; simp only [inPhase]; omega

/-- The key index identity: tap `j` of output `L·k + i` reads `x(L·k + i − j)`, which is block
    `k − D` of phase `p`, exactly when it exists (`D ≤ k` iff `j ≤ L·k + i`). -/
theorem blockIndex (L i j k : Nat) (hL : 0 < L) (hi : i < L) :
    (blockDelay L i j ≤ k ↔ j ≤ L * k + i) ∧
    (blockDelay L i j ≤ k → L * (k - blockDelay L i j) + inPhase L i j = L * k + i - j) := by
  have hs := blockDelay_spec L i j hL hi
  have hmono : ∀ a c : Nat, a ≤ c → L * a ≤ L * c := fun a c h => Nat.mul_le_mul_left L h
  constructor
  · constructor
    · intro h; have := hmono _ _ h; omega
    · intro h
      apply Nat.le_of_lt_succ
      have hlt : j + L - 1 - i < L * (k + 1) := by rw [Nat.mul_succ]; omega
      simp only [blockDelay]
      exact (Nat.div_lt_iff_lt_mul hL).2 (by rw [Nat.mul_comm] at hlt; exact hlt)
  · intro h
    have := hmono _ _ h
    simp only [inPhase]
    rw [Nat.mul_sub]
    omega

/-- **The L-parallel FIR is correct** for every block size L ≥ 1, every coefficient list and every input:
    serial-to-parallel, `blockFIR`, parallel-to-serial computes the FIR (eq. 3.5 for L = 3). -/
theorem blockFIR_correct (b : List Int) (L : Nat) (hL : 0 < L) (x : Signal Int) :
    fromBlocks L (blockFIR b L (toBlocks L x)) = firSpec b x := by
  funext n
  have hi : n % L < L := Nat.mod_lt n hL
  have hn : L * (n / L) + n % L = n := Nat.div_add_mod n L
  simp only [fromBlocks, blockFIR, firSpec]
  apply sumTo_congr
  intro j _
  congr 1
  obtain ⟨hiff, heq⟩ := blockIndex L (n % L) j (n / L) hL hi
  simp only [delay, toBlocks]
  by_cases hD : blockDelay L (n % L) j ≤ n / L
  · have hj : j ≤ n := by have := hiff.1 hD; omega
    simp only [hD, hj, if_true]
    rw [heq hD, hn]
  · have hj : ¬ j ≤ n := by intro h; exact hD (hiff.2 (by omega))
    simp only [hD, hj, if_false]

/-- The MIMO block FIR is exactly the blocked SISO FIR (the specification above). -/
theorem blockFIR_eq_blocked (b : List Int) (L : Nat) (hL : 0 < L) (x : Signal Int) (i : Nat) (hi : i < L) :
    blockFIR b L (toBlocks L x) i = blocked L (firSpec b) (toBlocks L x) i := by
  funext k
  simp only [blocked]
  rw [fromBlocks_toBlocks L hL, ← blockFIR_correct b L hL x, toBlocks_fromBlocks L _ i k hi]

/-! ### Property bounds -/

/-- Every block delay is at most ⌈(M − 1)/L⌉: the memory of each MIMO input line. -/
theorem blockDelay_le (L i j M : Nat) (hL : 0 < L) (hj : j < M) :
    blockDelay L i j ≤ (M - 1 + L - 1) / L :=
  Nat.div_le_div_right (by omega)

/-- Multiplications per clock: one per (output phase, tap). -/
def blockMults (L M : Nat) : Nat := L * M
/-- Two-input additions per clock: M − 1 per output phase. -/
def blockAdds (L M : Nat) : Nat := L * (M - 1)

/-- Hardware grows L-fold, operations per sample stay the same (L·M per L samples). -/
theorem blockMults_per_sample (L M : Nat) (hL : 0 < L) : blockMults L M / L = M := by
  simp only [blockMults]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hL]
theorem blockAdds_per_sample (L M : Nat) (hL : 0 < L) : blockAdds L M / L = M - 1 := by
  simp only [blockAdds]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hL]

/-! ### Fig. 3.10: the 3-parallel 3-tap FIR as a DFG (T_M = 10, T_A = 2, as on p. 72)

  Nodes: 0–2 inputs x(3k), x(3k+1), x(3k+2) (time 0); 3–11 multipliers (10 u.t.); 12–17 adders (2 u.t.).
  Output y(3k) = a·x(3k) + b·x(3k−1) + c·x(3k−2): x(3k−1) is x(3k+2) one block earlier, x(3k−2) is
  x(3k+1) one block earlier. -/

def fig310 : DFG :=
  DFG.ofList ([0, 0, 0] ++ List.replicate 9 10 ++ List.replicate 6 2)
    [ -- y(3k): a·x0, b·x2 (block delay), c·x1 (block delay)
      ⟨0, 3, 0⟩, ⟨2, 4, 1⟩, ⟨1, 5, 1⟩, ⟨3, 12, 0⟩, ⟨4, 12, 0⟩, ⟨12, 13, 0⟩, ⟨5, 13, 0⟩,
      -- y(3k+1): a·x1, b·x0, c·x2 (block delay)
      ⟨1, 6, 0⟩, ⟨0, 7, 0⟩, ⟨2, 8, 1⟩, ⟨6, 14, 0⟩, ⟨7, 14, 0⟩, ⟨14, 15, 0⟩, ⟨8, 15, 0⟩,
      -- y(3k+2): a·x2, b·x1, c·x0
      ⟨2, 9, 0⟩, ⟨1, 10, 0⟩, ⟨0, 11, 0⟩, ⟨9, 16, 0⟩, ⟨10, 16, 0⟩, ⟨16, 17, 0⟩, ⟨11, 17, 0⟩ ]

/-- The edge delays of Fig. 3.10 are exactly the block delays D(i, j) of `blockFIR`, and the input
    phases are p(i, j). -/
theorem fig310_blockDelays :
    (List.range 3).map (fun i => (List.range 3).map (fun j => (blockDelay 3 i j, inPhase 3 i j))) =
      [[(0, 0), (1, 2), (1, 1)], [(0, 1), (0, 0), (1, 2)], [(0, 2), (0, 1), (0, 0)]] := by decide

/-- 9 = L·M multipliers, 6 = L·(M − 1) adders, 3 block delays. -/
theorem fig310_counts :
    ((List.range 18).filter (fun v => fig310.time v == 10)).length = blockMults 3 3 ∧
    ((List.range 18).filter (fun v => fig310.time v == 2)).length = blockAdds 3 3 ∧
    (fig310.edges.map (·.delay)).sum = 3 := by decide

/-- **Eq. (3.6)**: the critical path is unchanged, T_M + 2T_A = 14 u.t. -/
theorem fig310_cp : fig310.CriticalPath 14 :=
  DFG.criticalPath_ofList _ ([0, 0, 0] ++ List.replicate 9 10 ++ [12, 14, 12, 14, 12, 14]) _ 14 [3, 12, 13]
    rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨3, 12, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨12, 13, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)

/-- With 3 outputs per clock its effective critical path is 14/3. -/
theorem fig310_effective : fig310.EffectiveCriticalPath 3 14 := ⟨by decide, fig310_cp⟩

/-- **Eq. (3.7)**: T_sample = T_clk / 3: the 3-parallel filter supports T_sample iff 14 ≤ 3·T_sample, while
    the serial filter (Fig. 3.1 with the same times) needs 14 ≤ T_sample. -/
theorem fig310_samplePeriod (Ts : Nat) : fig310.SupportsSamplePeriod 3 Ts ↔ 14 ≤ 3 * Ts :=
  fig310_effective.supports_iff Ts
theorem fig31_same_times (Ts : Nat) : (DFG.fig31 3 10 2).SupportsSamplePeriod 1 Ts ↔ 14 ≤ Ts :=
  DFG.fig31_samplePeriod 3 10 2 Ts (by decide)

/-- So with the same clock the parallel filter takes 3 samples where the serial filter takes 1. -/
theorem fig310_throughput : fig310.SupportsSamplePeriod 3 5 ∧ ¬ (DFG.fig31 3 10 2).SupportsSamplePeriod 1 5 := by
  rw [fig310_samplePeriod, fig31_same_times]; decide

end DSP
