/-
  Part 15: how far parallel (block) processing generalizes. Parhi §3.3 (printed p. 69–71 [86–88]),
  Ch. 5 unfolding (p. 120–124 [136–140]), Ch. 10 parallel IIR (p. 339–340 [352–353]).

  Book, p. 69: "parallel processing and pipelining techniques are duals of each other, and if a computation
  can be pipelined, it can also be processed in parallel." p. 70: "Parallel processing systems are also
  referred to as block processing systems". p. 121: "For each node U in the original DFG, draw the J nodes
  U_0, …, U_{J−1}. For each edge U → V with w delays in the original DFG, draw the J edges
  U_i → V_{(i+w)%J} with ⌊(i+w)/J⌋ delays". p. 124: "Property 5.3.1 Unfolding preserves the number of
  delays in a DFG." p. 340: "y(n + 4) = a⁴y(n) + a³u(n) + a²u(n+1) + au(n+2) + u(n+3) (10.51)".

  Results.
  1. Scope (`blocked_timeInvariant_iff`): the blocked version of a SISO system S is time-invariant at the
     block rate (so it can be built from block delays, one latch = L samples) **iff** S commutes with an
     L-sample delay. Every time-invariant system qualifies, linear or not, for every L; an L-periodically
     time-varying system qualifies for that L only (`modulator`: period 2, L = 2 yes, L = 1 no).
  2. Finite memory, linear or not (`blockFM_correct`): any y(n) = f(x(n), …, x(n − M + 1)) has an
     L-parallel structure that reads each input line through block delays ⌈(j − i)/L⌉ only, for every L.
     The FIR (finite convolution) is the case f = Σ b_j·_ ; a median or max filter is another.
  3. Infinite convolution (`blockConv_correct`): the same index map works, but output phase i of block k
     needs L·k + i + 1 taps, so it is a finite structure only when h has finite duration.
  4. Polyphase / pseudo-circulant form (`blockDelay_polyphase`, `inPhase_polyphase`): tap j = L·m + r of
     output phase i reads input phase (i − r) mod L with block delay m + [r > i]; grouping taps by r gives
     Y_i = Σ_p H_{i−p} X_p for p ≤ i and z_B⁻¹ H_{L+i−p} X_p for p > i.
  5. IIR, look-ahead (`iir1_lookahead`, `blockIIR1_correct`): y(n+1) = a·y(n) + u(n) becomes
     y(n + L) = a^L·y(n) + Σ a^{L−1−r}·u(n + r) (eq. 10.51); the block recursion keeps one block delay in
     its loop, with multiplier a^L (pole a → a^L).
  6. Unfolding, any DFG (`unfold_sol`, `fold_sol`, `unfold_determinate`): J-unfolding of a general DFG
     (loops, any delays, nonlinear node functions) maps solutions to solutions both ways; with the book's
     edge rule (`unfold_edge_book`) and Property 5.3.1 (`unfold_delays`).
-/
import DspKb.Parallel

set_option linter.unusedSectionVars false

namespace DSP

/-! ### The one index identity behind everything -/

/-- Tap `j` of output phase `i`, read through block delay `blockDelay L i j` on input line
    `inPhase L i j`, is exactly `x(L·k + i − j)` (with zero before time 0). -/
theorem blockTap {α : Type} [Zero α] (L i j : Nat) (hL : 0 < L) (hi : i < L) (s : Signal α) (k : Nat) :
    delay (blockDelay L i j) (toBlocks L s (inPhase L i j)) k = delay j s (L * k + i) := by
  obtain ⟨hiff, heq⟩ := blockIndex L i j k hL hi
  simp only [delay, toBlocks]
  by_cases hD : blockDelay L i j ≤ k
  · have hj : j ≤ L * k + i := hiff.1 hD
    simp only [hD, hj, if_true]; rw [heq hD]
  · have hj : ¬ j ≤ L * k + i := fun h => hD (hiff.2 h)
    simp only [hD, hj, if_false]

/-! ### 1. Scope: which systems have a block-delay (block time-invariant) parallel form -/

/-- `S` commutes with a delay of `L` samples (L-periodic time invariance). -/
def TimeInvariantBy {α : Type} [Zero α] (L : Nat) (S : System α) : Prop := ∀ x, S (delay L x) = delay L (S x)

theorem TimeInvariant.by_ {α : Type} [Zero α] {S : System α} (h : TimeInvariant S) (L : Nat) : TimeInvariantBy L S :=
  fun x => h L x

/-- Delaying the serial input by L samples delays every block line by one block. -/
theorem toBlocks_delay {α : Type} [Zero α] (L : Nat) (x : Signal α) (i : Nat) (hi : i < L) :
    toBlocks L (delay L x) i = delay 1 (toBlocks L x i) := by
  funext k
  simp only [toBlocks, delay]
  by_cases hk : 1 ≤ k
  · have h1 : L ≤ L * k + i := by
      have : L * 1 ≤ L * k := Nat.mul_le_mul_left L hk
      omega
    have h2 : L * k + i - L = L * (k - 1) + i := by rw [Nat.mul_sub, Nat.mul_one]; have : L * 1 ≤ L * k := Nat.mul_le_mul_left L hk; omega
    simp only [h1, hk, if_true, h2]
  · have hk0 : k = 0 := by omega
    subst hk0
    have h1 : ¬ L ≤ L * 0 + i := by omega
    simp only [h1, hk, if_false]

/-- Delaying every block line by one block delays the serial output by L samples. -/
theorem fromBlocks_delay {α : Type} [Zero α] (L : Nat) (hL : 0 < L) (X : Nat → Signal α) :
    fromBlocks L (fun p => delay 1 (X p)) = delay L (fromBlocks L X) := by
  funext n
  simp only [fromBlocks, delay]
  have hn := Nat.div_add_mod n L
  have hr := Nat.mod_lt n hL
  by_cases h : L ≤ n
  · have hq : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).2 (by omega)
    have e1 : (n - L) % L = n % L := by
      conv => lhs; rw [← hn]
      have : L * (n / L) + n % L - L = L * (n / L - 1) + n % L := by
        rw [Nat.mul_sub, Nat.mul_one]; have : L * 1 ≤ L * (n / L) := Nat.mul_le_mul_left L hq; omega
      rw [this, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have e2 : (n - L) / L = n / L - 1 := by
      conv => lhs; rw [← hn]
      have : L * (n / L) + n % L - L = L * (n / L - 1) + n % L := by
        rw [Nat.mul_sub, Nat.mul_one]; have : L * 1 ≤ L * (n / L) := Nat.mul_le_mul_left L hq; omega
      rw [this, Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
    simp only [hq, h, if_true, e1, e2]
  · have hq : ¬ 1 ≤ n / L := by
      intro hq; have := (Nat.le_div_iff_mul_le hL).1 hq; omega
    simp only [hq, h, if_false]

/-- The block system commutes with one block delay on every line. -/
def BlockTimeInvariant {α : Type} [Zero α] (L : Nat) (B : (Nat → Signal α) → (Nat → Signal α)) : Prop :=
  ∀ X i, i < L → B (fun p => delay 1 (X p)) i = delay 1 (B X i)

/-- **Scope of parallel processing.** The L-blocked version of S can be built from block delays
    (is block time-invariant) iff S commutes with an L-sample delay. -/
theorem blocked_timeInvariant_iff {α : Type} [Zero α] (L : Nat) (hL : 0 < L) (S : System α) :
    BlockTimeInvariant L (blocked L S) ↔ TimeInvariantBy L S := by
  constructor
  · intro hB x
    have e1 : (fun p => toBlocks L (delay L x) p) = fun p => if p < L then delay 1 (toBlocks L x p) else toBlocks L (delay L x) p := by
      funext p; by_cases hp : p < L
      · simp only [hp, if_true]; exact toBlocks_delay L x p hp
      · simp only [hp, if_false]
    calc S (delay L x) = fromBlocks L (blocked L S (toBlocks L (delay L x))) := (blocked_correct L hL S _).symm
      _ = fromBlocks L (fun p => blocked L S (fun q => delay 1 (toBlocks L x q)) p) := by
          funext n
          simp only [fromBlocks]
          have hr := Nat.mod_lt n hL
          simp only [blocked]
          rw [fromBlocks_toBlocks L hL]
          congr 2
          funext m
          simp only [fromBlocks]
          have := congrFun (toBlocks_delay L x (m % L) (Nat.mod_lt m hL)) (m / L)
          simp only [toBlocks] at this ⊢
          rw [Nat.div_add_mod] at this
          exact this
      _ = fromBlocks L (fun p => delay 1 (blocked L S (toBlocks L x) p)) := by
          funext n; simp only [fromBlocks]; exact congrFun (hB _ _ (Nat.mod_lt n hL)) _
      _ = delay L (fromBlocks L (blocked L S (toBlocks L x))) := fromBlocks_delay L hL _
      _ = delay L (S x) := by rw [blocked_correct L hL]
  · intro hS X i hi
    simp only [blocked]
    rw [fromBlocks_delay L hL, hS, toBlocks_delay L _ i hi]

theorem blocked_timeInvariant {α : Type} [Zero α] (L : Nat) (hL : 0 < L) (S : System α) (h : TimeInvariant S) :
    BlockTimeInvariant L (blocked L S) :=
  (blocked_timeInvariant_iff L hL S).2 (h.by_ L)

/-- A periodically time-varying system: y(n) = x(n) for even n, −x(n) for odd n. -/
def modulator : System Int := fun x n => if n % 2 = 0 then x n else - x n

theorem modulator_by2 : TimeInvariantBy 2 modulator := by
  intro x; funext n; simp only [modulator, delay]
  by_cases h : 2 ≤ n
  · have : (n - 2) % 2 = n % 2 := by omega
    simp only [h, if_true, this]
  · simp only [h, if_false]; split <;> rfl

theorem modulator_not_by1 : ¬ TimeInvariantBy 1 modulator := by
  intro h
  have := congrFun (h (fun _ => 1)) 1
  simp [modulator, delay] at this

/-- So the 2-blocked modulator has a block-delay structure; with L = 1 (no blocking) it is not TI. -/
theorem modulator_block2 : BlockTimeInvariant 2 (blocked 2 modulator) :=
  (blocked_timeInvariant_iff 2 (by decide) _).2 modulator_by2

/-! ### 2. Any finite-memory system, linear or not -/

/-- The window x(n), x(n − 1), …, x(n − M + 1). -/
def window {α : Type} [Zero α] (M : Nat) (x : Signal α) (n : Nat) : List α := (List.range M).map (fun j => delay j x n)

/-- Finite-memory system: y(n) = f(window). Linear (FIR) or nonlinear (median, max, Volterra, …). -/
def finiteMemory {α : Type} [Zero α] (M : Nat) (f : List α → α) : System α := fun x n => f (window M x n)

/-- Its L-parallel form: phase i at block k applies f to taps read through block delays. -/
def blockFM {α : Type} [Zero α] (M : Nat) (f : List α → α) (L : Nat) (X : Nat → Signal α) (i : Nat) : Signal α :=
  fun k => f ((List.range M).map (fun j => delay (blockDelay L i j) (X (inPhase L i j)) k))

/-- **Any finite-memory system, linear or nonlinear, has an L-parallel block-delay structure**, for every L. -/
theorem blockFM_correct {α : Type} [Zero α] (M : Nat) (f : List α → α) (L : Nat) (hL : 0 < L) (x : Signal α) :
    fromBlocks L (blockFM M f L (toBlocks L x)) = finiteMemory M f x := by
  funext n
  have hi : n % L < L := Nat.mod_lt n hL
  simp only [fromBlocks, blockFM, finiteMemory, window]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [blockTap L _ j hL hi, Nat.div_add_mod]

/-- Example: the 2-tap running maximum (nonlinear, as in a compare–select). -/
def maxOf : List Int → Int := fun l => l.foldl max (l.headD 0)

theorem blockMax_correct (L : Nat) (hL : 0 < L) (x : Signal Int) :
    fromBlocks L (blockFM 2 maxOf L (toBlocks L x)) = finiteMemory 2 maxOf x :=
  blockFM_correct 2 maxOf L hL x

/-- The FIR is the finite-memory system with f = dot product with the coefficients. -/
def dot (b : List Int) (w : List Int) : Int := sumTo b.length (fun j => coeffs b j * w.getD j 0)

theorem firSpec_finiteMemory (b : List Int) : firSpec b = finiteMemory b.length (dot b) := by
  funext x n
  simp only [firSpec, finiteMemory, dot, window]
  apply sumTo_congr; intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-! ### 3. Infinite convolution: correct, but unbounded taps -/

/-- Block form of causal convolution with any (possibly infinite) h: output phase i of block k uses
    L·k + i + 1 taps, so it is a finite structure only when h has finite duration. -/
def blockConv (h : Signal Int) (L : Nat) (X : Nat → Signal Int) (i : Nat) : Signal Int :=
  fun k => sumTo (L * k + i + 1) (fun j => h j * delay (blockDelay L i j) (X (inPhase L i j)) k)

theorem blockConv_correct (h : Signal Int) (L : Nat) (hL : 0 < L) (x : Signal Int) :
    fromBlocks L (blockConv h L (toBlocks L x)) = conv h x := by
  funext n
  have hi : n % L < L := Nat.mod_lt n hL
  have hn : L * (n / L) + n % L = n := Nat.div_add_mod n L
  simp only [fromBlocks, blockConv, conv]
  rw [hn]
  apply sumTo_congr; intro j hj
  rw [blockTap L _ j hL hi, hn]
  simp only [delay]
  have : j ≤ n := by omega
  simp only [this, if_true]

/-- With finite duration M the block convolution is the L-parallel FIR (M taps). -/
theorem blockConv_finite (b : List Int) (L : Nat) (hL : 0 < L) (x : Signal Int) :
    fromBlocks L (blockConv (coeffs b) L (toBlocks L x)) = fromBlocks L (blockFIR b L (toBlocks L x)) := by
  rw [blockConv_correct _ _ hL, blockFIR_correct _ _ hL, firSpec_eq_conv]

/-! ### 4. Polyphase / pseudo-circulant structure -/

/-- Tap j = L·m + r of output phase i has block delay m, plus one when r > i. -/
theorem blockDelay_polyphase (L i m r : Nat) (hL : 0 < L) (hi : i < L) (hr : r < L) :
    blockDelay L i (L * m + r) = m + (if r ≤ i then 0 else 1) := by
  simp only [blockDelay]
  by_cases h : r ≤ i
  · simp only [h, if_true, Nat.add_zero]
    have : L * m + r + L - 1 - i = (r + L - 1 - i) + L * m := by omega
    rw [this, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · simp only [h, if_false]
    have : L * m + r + L - 1 - i = (r - 1 - i) + L * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- … and it reads input phase (i − r) mod L. -/
theorem inPhase_polyphase (L i m r : Nat) (hL : 0 < L) (hi : i < L) (hr : r < L) :
    inPhase L i (L * m + r) = if r ≤ i then i - r else L + i - r := by
  simp only [inPhase]
  rw [blockDelay_polyphase L i m r hL hi hr]
  by_cases h : r ≤ i
  · simp only [h, if_true, Nat.add_zero]; omega
  · simp only [h, if_false, Nat.mul_add, Nat.mul_one]; omega

/-! ### 5. IIR: look-ahead block recursion (Ch. 10, Example 10.5.1) -/

/-- First-order IIR y(n + 1) = a·y(n) + u(n), y(0) = 0 (eq. 10.50). -/
def iir1 (a : Int) (u : Signal Int) : Nat → Int
  | 0 => 0
  | n + 1 => a * iir1 a u n + u n

/-- **Look-ahead** (eq. 10.51 for L = 4): y(n + t) = a^t·y(n) + Σ_{r<t} a^{t−1−r}·u(n + r). -/
theorem iir1_lookahead (a : Int) (u : Signal Int) (n t : Nat) :
    iir1 a u (n + t) = a ^ t * iir1 a u n + sumTo t (fun r => a ^ (t - 1 - r) * u (n + r)) := by
  induction t with
  | zero => simp [sumTo_zero, Int.pow_zero]
  | succ t ih =>
    rw [← Nat.add_assoc, iir1, ih, sumTo_succ]
    have hs : sumTo t (fun r => a ^ (t + 1 - 1 - r) * u (n + r)) = a * sumTo t (fun r => a ^ (t - 1 - r) * u (n + r)) := by
      rw [← sumTo_mul]; apply sumTo_congr; intro r hr
      have : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm (a ^ (t - 1 - r)) a, Int.mul_assoc]
    rw [hs, Int.pow_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Int.pow_zero, Int.one_mul]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm a (a ^ t), Int.add_assoc]

/-- The L-parallel IIR state: Y(k) = y(L·k), one block delay in the loop, loop multiplier a^L. -/
def blockIIR1State (a : Int) (L : Nat) (U : Nat → Signal Int) : Nat → Int
  | 0 => 0
  | k + 1 => a ^ L * blockIIR1State a L U k + sumTo L (fun r => a ^ (L - 1 - r) * U r k)

/-- Output phase i of block k (straightforward block form, Fig. 10.15). -/
def blockIIR1 (a : Int) (L : Nat) (U : Nat → Signal Int) (i : Nat) : Signal Int :=
  fun k => a ^ i * blockIIR1State a L U k + sumTo i (fun r => a ^ (i - 1 - r) * U r k)

theorem blockIIR1State_correct (a : Int) (L : Nat) (u : Signal Int) (k : Nat) :
    blockIIR1State a L (toBlocks L u) k = iir1 a u (L * k) := by
  induction k with
  | zero => simp [blockIIR1State, iir1]
  | succ k ih =>
    rw [blockIIR1State, ih, Nat.mul_succ, iir1_lookahead]
    rfl

/-- **The look-ahead L-parallel first-order IIR is correct**, for every L ≥ 1, a and input. -/
theorem blockIIR1_correct (a : Int) (L : Nat) (_hL : 0 < L) (u : Signal Int) :
    fromBlocks L (blockIIR1 a L (toBlocks L u)) = iir1 a u := by
  funext n
  simp only [fromBlocks, blockIIR1]
  rw [blockIIR1State_correct]
  have hn := Nat.div_add_mod n L
  conv => rhs; rw [← hn]
  rw [iir1_lookahead]
  rfl

/-! ### 6. Unfolding a general DFG (Ch. 5) -/

/-- A general DFG: node `v` computes `fn v` of the external input sample and its incoming signals,
    each incoming edge given as (source node, delays), in order. Loops, any delays, nonlinear nodes. -/
structure GDFG (α : Type) where
  ins : Nat → List (Nat × Nat)
  fn : Nat → α → List α → α

section GenericValues
variable {α : Type} [Zero α]

/-- `s` (one signal per node) is a behaviour of the DFG under external inputs `inp`. -/
def GDFG.Sol (G : GDFG α) (inp : Nat → Signal α) (s : Nat → Signal α) : Prop :=
  ∀ v n, s v n = G.fn v (inp v n) ((G.ins v).map (fun e => delay e.2 (s e.1) n))

/-- J-unfolding: node v' = v·J + q is copy q of v; it reads copy `inPhase J q w` of the source through
    `blockDelay J q w` delays (the book's edge rule, `unfold_edge_book`). -/
def GDFG.unfold (J : Nat) (G : GDFG α) : GDFG α where
  ins v' := (G.ins (v' / J)).map (fun e => (e.1 * J + inPhase J (v' % J) e.2, blockDelay J (v' % J) e.2))
  fn v' := G.fn (v' / J)

/-- Book, p. 121: edge U_i → V_{(i+w)%J} with ⌊(i+w)/J⌋ delays. Here, for the copy q of V, the source
    copy is i = inPhase J q w, and indeed (i + w) % J = q and ⌊(i + w)/J⌋ = blockDelay J q w. -/
theorem unfold_edge_book (J q w : Nat) (hJ : 0 < J) (hq : q < J) :
    (inPhase J q w + w) % J = q ∧ (inPhase J q w + w) / J = blockDelay J q w := by
  have hs := blockDelay_spec J q w hJ hq
  have e : inPhase J q w + w = q + J * blockDelay J q w := by simp only [inPhase]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq, Nat.add_mul_div_left _ _ hJ,
    Nat.div_eq_of_lt hq, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem split_idx (J u p : Nat) (hJ : 0 < J) (hp : p < J) : (u * J + p) / J = u ∧ (u * J + p) % J = p := by
  constructor
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hp, Nat.zero_add]
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

/-- Copy index of node `v` and phase `q`. -/
def unfoldSig (J : Nat) (s : Nat → Signal α) : Nat → Signal α := fun v' => toBlocks J (s (v' / J)) (v' % J)
def foldSig (J : Nat) (S : Nat → Signal α) : Nat → Signal α := fun v => fromBlocks J (fun q => S (v * J + q))

/-- **Unfolding is correct, for any DFG**: every behaviour of G, read in blocks of J, is a behaviour of
    the J-unfolded DFG with the blocked input. -/
theorem unfold_sol (J : Nat) (hJ : 0 < J) (G : GDFG α) (x : Signal α) (s : Nat → Signal α)
    (h : G.Sol (fun _ => x) s) :
    (G.unfold J).Sol (fun v' => toBlocks J x (v' % J)) (unfoldSig J s) := by
  intro v' k
  have hq : v' % J < J := Nat.mod_lt v' hJ
  simp only [unfoldSig, GDFG.unfold, List.map_map]
  conv => lhs; simp only [toBlocks]; rw [h]
  simp only [toBlocks]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  have hp := inPhase_lt J (v' % J) e.2 hJ hq
  obtain ⟨h1, h2⟩ := split_idx J e.1 _ hJ hp
  rw [h1, h2]
  exact (blockTap J (v' % J) e.2 hJ hq (s e.1) k).symm

/-- … and conversely every behaviour of the unfolded DFG, read serially, is a behaviour of G. -/
theorem fold_sol (J : Nat) (hJ : 0 < J) (G : GDFG α) (x : Signal α) (S : Nat → Signal α)
    (h : (G.unfold J).Sol (fun v' => toBlocks J x (v' % J)) S) :
    G.Sol (fun _ => x) (foldSig J S) := by
  intro v n
  have hq : n % J < J := Nat.mod_lt n hJ
  have hn := Nat.div_add_mod n J
  obtain ⟨a1, a2⟩ := split_idx J v (n % J) hJ hq
  simp only [foldSig, fromBlocks]
  rw [h]
  simp only [GDFG.unfold, List.map_map, a1, a2, toBlocks, hn]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  have hp := inPhase_lt J (n % J) e.2 hJ hq
  have ht : S (e.1 * J + inPhase J (n % J) e.2) =
      toBlocks J (fromBlocks J (fun q => S (e.1 * J + q))) (inPhase J (n % J) e.2) := by
    funext k; rw [toBlocks_fromBlocks J _ _ k hp]
  rw [ht, blockTap J (n % J) e.2 hJ hq, hn]

theorem fold_unfold (J : Nat) (hJ : 0 < J) (s : Nat → Signal α) : foldSig J (unfoldSig J s) = s := by
  funext v n
  simp only [foldSig, unfoldSig, fromBlocks, toBlocks]
  obtain ⟨a1, a2⟩ := split_idx J v (n % J) hJ (Nat.mod_lt n hJ)
  rw [a1, a2, Nat.div_add_mod]

theorem unfold_fold (J : Nat) (hJ : 0 < J) (S : Nat → Signal α) : unfoldSig J (foldSig J S) = S := by
  funext v' k
  simp only [foldSig, unfoldSig]
  rw [toBlocks_fromBlocks J _ _ k (Nat.mod_lt v' hJ), Nat.mul_comm, Nat.div_add_mod]

/-- If G has exactly one behaviour per input (e.g. every loop has a delay), so does its unfolding, and the
    unfolded DFG computes the same signals. -/
theorem unfold_determinate (J : Nat) (hJ : 0 < J) (G : GDFG α) (x : Signal α)
    (hdet : ∀ s s', G.Sol (fun _ => x) s → G.Sol (fun _ => x) s' → s = s')
    (S S' : Nat → Signal α)
    (hS : (G.unfold J).Sol (fun v' => toBlocks J x (v' % J)) S)
    (hS' : (G.unfold J).Sol (fun v' => toBlocks J x (v' % J)) S') : S = S' := by
  have := hdet _ _ (fold_sol J hJ G x S hS) (fold_sol J hJ G x S' hS')
  rw [← unfold_fold J hJ S, ← unfold_fold J hJ S', this]

/-- J copies of every node and every edge. -/
theorem unfold_ins_length (J : Nat) (G : GDFG α) (v' : Nat) :
    ((G.unfold J).ins v').length = (G.ins (v' / J)).length := by
  simp [GDFG.unfold]

end GenericValues

private theorem blockDelay_small (J q w : Nat) (hq : q < J) (hw : w ≤ J) :
    blockDelay J q w = if q < w then 1 else 0 := by
  simp only [blockDelay]
  by_cases h : q < w
  · simp only [h, if_true]
    have : w + J - 1 - q = (w - 1 - q) + J * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  · simp only [h, if_false]; exact Nat.div_eq_of_lt (by omega)

private theorem blockDelay_addJ (J q w : Nat) (hJ : 0 < J) (hq : q < J) :
    blockDelay J q (w + J) = blockDelay J q w + 1 := by
  simp only [blockDelay]
  have : w + J + J - 1 - q = (w + J - 1 - q) + J * 1 := by omega
  rw [this, Nat.add_mul_div_left _ _ hJ]

private theorem sum_indicator (n w : Nat) : sumTo n (fun q => if q < w then (1 : Int) else 0) = ((min n w : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih]
    by_cases h : n < w
    · simp only [h, if_true]; omega
    · simp only [h, if_false]; omega

/-- **Property 5.3.1, unfolding preserves the number of delays**: the J copies of an edge with w delays
    carry w delays in total. -/
theorem unfold_delays (J : Nat) (hJ : 0 < J) (w : Nat) :
    sumTo J (fun q => (blockDelay J q w : Int)) = w := by
  induction w using Nat.strongRecOn with
  | _ w ih =>
    by_cases hw : w ≤ J
    · rw [sumTo_congr J _ (fun q => if q < w then (1 : Int) else 0) (fun q hq => by
          rw [blockDelay_small J q w hq hw]; split <;> simp <;> omega), sum_indicator]
      omega
    · have e : w = (w - J) + J := by omega
      have := ih (w - J) (by omega)
      rw [sumTo_congr J _ (fun q => (blockDelay J q (w - J) : Int) + 1) (fun q hq => by
          conv => lhs; rw [e]
          rw [blockDelay_addJ J q _ hJ hq]; simp), sumTo_add, this]
      have h1 : sumTo J (fun _ => (1 : Int)) = J := by
        rw [sumTo_congr J _ (fun q => if q < J then (1 : Int) else 0) (fun q hq => by simp [hq]), sum_indicator]
        simp
      omega

end DSP
