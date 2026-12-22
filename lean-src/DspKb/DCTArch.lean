/-
  Part 34: DCT architectures. Parhi §9.3 (p. 275–286 [289–300]).

  Each architecture is an `Arch` term, proved to compute the DCT (9.46), with its cost proved for every size it covers.

    `direct`   any N        N(N−1) + 1 multiplications   (57 for N = 8; the book's 56 leaves out the factor 1/√2 of X(0))
    `evenOdd`  N = 2^m      (4^m + 2)/3                  (22 for N = 8: Figs. 9.10 and 9.12)
    `fig914`   N = 8        13, 31 additions             (Fig. 9.14, reached from its 16-multiplier form by `Derives`)
    `fast`     N = 2^m      m·2^(m−1) + 1                (13 for N = 8: §9.3.2, decimation in frequency)

  "the number of multiplications is reduced from 56 to 13" (p. 277), with 22 after the first step (p. 279).
  `idct_of_dct`: transposing any of them gives an inverse DCT architecture with the same number of multiplications.
-/
import DspKb.DCT

set_option linter.unusedSectionVars false

namespace DSP

open Lean.Grind (CommRing)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem gsum_const (n a : Nat) : gsum n (fun _ => a) = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [gsum_succ, ih, Nat.succ_mul]

namespace Arch
variable {R : Type} [CommRing R]

/-- To identify the matrix it is enough to know the outputs. -/
theorem implements_of_eval (a : Arch R) (m n : Nat) (M : Nat → Nat → R) (hl : a.Lin) (hm : a.nout = m) (hn : a.nin = n)
    (h : ∀ x : Nat → R, ∀ i, i < m → a.eval x i = gsum n (fun j => M i j * x j)) : a.Implements m n M := by
  refine ⟨hl, hm, hn, fun i hi j hj => ?_⟩
  have key : ∀ A : Nat → R, gsum n (fun l => A l * (if l = j then 1 else 0)) = A j := fun A => by
    rw [gsum_single n j _ hj (fun l _ hne => by rw [if_neg hne]; grind), if_pos rfl]; grind
  have := h (fun l => if l = j then 1 else 0) i hi
  rw [eval_eq a hl, hn, key (fun l => a.toMat i l), key (fun l => M i l)] at this; exact this

omit [CommRing R] in
theorem mults_seq (a b : Arch R) : (seq a b).mults = a.mults + b.mults := rfl
omit [CommRing R] in
theorem mults_par (a b : Arch R) : (par a b).mults = a.mults + b.mults := rfl
omit [CommRing R] in
theorem adds_seq (a b : Arch R) : (seq a b).adds = a.adds + b.adds := rfl
omit [CommRing R] in
theorem adds_par (a b : Arch R) : (par a b).adds = a.adds + b.adds := rfl

/-- A diagonal stage: gains only. -/
def diag (n : Nat) (g : Nat → Coef R) : Arch R := mat n n (fun i j => if i = j then g i else .zero)

theorem eval_diag (n : Nat) (g : Nat → Coef R) (x : Nat → R) (i : Nat) (hi : i < n) : (diag n g).eval x i = (g i).val * x i := by
  simp only [diag, eval, if_pos hi]
  rw [gsum_single n i _ hi (fun j _ hne => by rw [if_neg (fun e => hne e.symm)]; simp only [Coef.val]; grind), if_pos rfl]

theorem diag_mults (n : Nat) (g : Nat → Coef R) : (diag n g).mults = gsum n (fun i => (g i).isMul) := by
  simp only [diag, mults]; apply gsum_congr; intro i hi
  rw [gsum_single n i _ hi (fun j _ hne => by rw [if_neg (fun e => hne e.symm)]; rfl), if_pos rfl]

theorem diag_adds (n : Nat) (g : Nat → Coef R) : (diag n g).adds = 0 := by
  simp only [diag, adds]; apply gsum_eq_zero; intro i hi
  rw [gsum_single n i _ hi (fun j _ hne => by rw [if_neg (fun e => hne e.symm)]; rfl), if_pos rfl]
  cases g i <;> rfl

/-- Input butterflies on mirrored samples: x(n) + x(2M−1−n), then x(n) − x(2M−1−n). -/
def mirror (M : Nat) : Arch R := mat (2 * M) (2 * M) (fun i j =>
  if i < M then (if j = i then .one else if j = 2 * M - 1 - i then .one else .zero)
  else if j = i - M then .one else if j = 2 * M - 1 - (i - M) then .neg else .zero)

theorem eval_mirror_lo (M : Nat) (x : Nat → R) (n : Nat) (hn : n < M) :
    (mirror M).eval x n = x n + x (2 * M - 1 - n) := by
  simp only [mirror, eval, if_pos hn, if_pos (show n < 2 * M by omega)]
  rw [gsum_two (2 * M) n (2 * M - 1 - n) _ (by omega) (by omega) (fun j _ h1 h2 => by
    rw [if_neg h1, if_neg h2]; simp only [Coef.val]; grind), if_pos rfl, if_neg (by omega), if_pos rfl]
  simp only [Coef.val]; grind

theorem eval_mirror_hi (M : Nat) (x : Nat → R) (n : Nat) (hn : n < M) :
    (mirror M).eval x (M + n) = x n - x (2 * M - 1 - n) := by
  simp only [mirror, eval, if_neg (show ¬ M + n < M by omega), if_pos (show M + n < 2 * M by omega), Nat.add_sub_cancel_left]
  rw [gsum_two (2 * M) n (2 * M - 1 - n) _ (by omega) (by omega) (fun j _ h1 h2 => by
    rw [if_neg h1, if_neg h2]; simp only [Coef.val]; grind), if_pos rfl, if_neg (by omega), if_pos rfl]
  simp only [Coef.val]; grind

omit [CommRing R] in
theorem mirror_cost (M : Nat) : (mirror M : Arch R).mults = 0 ∧ (mirror M : Arch R).adds = 2 * M := by
  constructor
  · simp only [mirror, mults]; apply gsum_eq_zero; intro i _; apply gsum_eq_zero; intro j _
    split <;> split <;> first | rfl | (split <;> rfl)
  · simp only [mirror, adds]
    rw [gsum_congr (2 * M) _ (fun _ => 1) (fun i hi => ?_), gsum_const, Nat.mul_one]
    by_cases h : i < M
    · simp only [if_pos h]
      rw [gsum_two (2 * M) i (2 * M - 1 - i) _ (by omega) (by omega) (fun j _ h1 h2 => by rw [if_neg h1, if_neg h2]; rfl),
        if_pos rfl, if_neg (by omega), if_pos rfl]; rfl
    · simp only [if_neg h]
      rw [gsum_two (2 * M) (i - M) (2 * M - 1 - (i - M)) _ (by omega) (by omega) (fun j _ h1 h2 => by rw [if_neg h1, if_neg h2]; rfl),
        if_pos rfl, if_neg (by omega), if_pos rfl]; rfl

/-- Interleave: output 2k from lane k, output 2k+1 from lane M+k. -/
def shuffle (M : Nat) : Arch R := mat (2 * M) (2 * M) (fun i j =>
  if j = (if i % 2 = 0 then i / 2 else M + i / 2) then .one else .zero)

theorem eval_shuffle (M : Nat) (x : Nat → R) (i : Nat) (hi : i < 2 * M) :
    (shuffle M).eval x i = x (if i % 2 = 0 then i / 2 else M + i / 2) := by
  simp only [shuffle, eval, if_pos hi]
  rw [gsum_single (2 * M) (if i % 2 = 0 then i / 2 else M + i / 2) _ (by split <;> omega)
    (fun j _ h => by rw [if_neg h]; simp only [Coef.val]; grind), if_pos rfl]; simp only [Coef.val]; grind

omit [CommRing R] in
theorem shuffle_cost (M : Nat) : (shuffle M : Arch R).mults = 0 ∧ (shuffle M : Arch R).adds = 0 := by
  constructor
  · simp only [shuffle, mults]; apply gsum_eq_zero; intro i _; apply gsum_eq_zero; intro j _; repeat' split
    all_goals rfl
  · simp only [shuffle, adds]; apply gsum_eq_zero; intro i hi
    rw [gsum_single (2 * M) (if i % 2 = 0 then i / 2 else M + i / 2) _ (by split <;> omega) (fun j _ h => by rw [if_neg h]; rfl),
      if_pos rfl]; rfl

/-- Interleave and add neighbours: output 2k from lane k, output 2k+1 = lane(M+k) + lane(M+k+1), without the last term. -/
def shuffleAdd (M : Nat) : Arch R := mat (2 * M) (2 * M) (fun i j =>
  if j = (if i % 2 = 0 then i / 2 else M + i / 2) then .one
  else if i % 2 = 1 ∧ j = M + i / 2 + 1 then .one else .zero)

theorem eval_shuffleAdd_even (M : Nat) (x : Nat → R) (k : Nat) (hk : k < M) : (shuffleAdd M).eval x (2 * k) = x k := by
  simp only [shuffleAdd, eval, if_pos (show 2 * k < 2 * M by omega), show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, if_true]
  rw [gsum_single (2 * M) k _ (by omega) (fun j _ h => by rw [if_neg h, if_neg (by omega)]; simp only [Coef.val]; grind), if_pos rfl]
  simp only [Coef.val]; grind

theorem eval_shuffleAdd_odd (M : Nat) (x : Nat → R) (k : Nat) (hk : k < M) :
    (shuffleAdd M).eval x (2 * k + 1) = x (M + k) + (if k + 1 < M then x (M + k + 1) else 0) := by
  simp only [shuffleAdd, eval, if_pos (show 2 * k + 1 < 2 * M by omega), show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k + 1) / 2 = k by omega, if_neg (show ¬ (1 = 0) by omega), true_and]
  by_cases h : k + 1 < M
  · rw [if_pos h, gsum_two (2 * M) (M + k) (M + k + 1) _ (by omega) (by omega) (fun j _ h1 h2 => by
      rw [if_neg h1, if_neg h2]; simp only [Coef.val]; grind), if_pos rfl, if_neg (by omega), if_pos rfl]
    simp only [Coef.val]; grind
  · rw [if_neg h, gsum_single (2 * M) (M + k) _ (by omega) (fun j hj h1 => by
      rw [if_neg h1, if_neg (by omega)]; simp only [Coef.val]; grind), if_pos rfl]; simp only [Coef.val]; grind

omit [CommRing R] in
theorem shuffleAdd_cost (M : Nat) : (shuffleAdd M : Arch R).mults = 0 ∧ (shuffleAdd M : Arch R).adds = M - 1 := by
  constructor
  · simp only [shuffleAdd, mults]; apply gsum_eq_zero; intro i _; apply gsum_eq_zero; intro j _; repeat' split
    all_goals rfl
  · have row : ∀ i, i < 2 * M → gsum (2 * M) (fun j => (if j = (if i % 2 = 0 then i / 2 else M + i / 2) then Coef.one
        else if i % 2 = 1 ∧ j = M + i / 2 + 1 then .one else .zero : Coef R).isEdge) - 1 =
        if i % 2 = 1 ∧ i / 2 + 1 < M then 1 else 0 := by
      intro i hi
      by_cases h : i % 2 = 1 ∧ i / 2 + 1 < M
      · have h0 : ¬ i % 2 = 0 := by omega
        simp only [if_neg h0]; simp only [h.1, true_and, if_pos h.2]
        rw [gsum_two (2 * M) (M + i / 2) (M + i / 2 + 1) _ (by omega) (by omega) (fun j _ h1 h2 => by rw [if_neg h1, if_neg h2]; rfl),
          if_pos rfl, if_neg (by omega), if_pos rfl]; rfl
      · rw [if_neg h, gsum_single (2 * M) (if i % 2 = 0 then i / 2 else M + i / 2) _ (by split <;> omega) (fun j hj h1 => by
          rw [if_neg h1, if_neg (by omega)]; rfl), if_pos rfl]; rfl
    simp only [shuffleAdd, adds]
    rw [gsum_congr (2 * M) _ _ row, gsum_even_odd, gsum_eq_zero M _ (fun k _ => if_neg (by omega)),
      gsum_congr M _ (fun k => if k + 1 < M then 1 else 0) (fun k _ => by
        simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, true_and])]
    cases M with
    | zero => rfl
    | succ M =>
      rw [gsum_succ, if_neg (by omega), gsum_congr M _ (fun _ => 1) (fun k hk => if_pos (by omega)), gsum_const]; omega

/-- A full matrix of gains. -/
def full (m n : Nat) (g : Nat → Nat → R) : Arch R := mat m n (fun i j => .mul (g i j))

omit [CommRing R] in
theorem full_cost (m n : Nat) (g : Nat → Nat → R) : (full m n g).mults = m * n ∧ (full m n g).adds = m * (n - 1) := by
  simp only [full, mults, adds, Coef.isMul, Coef.isEdge, gsum_const, Nat.mul_one, and_self]

end Arch

namespace DCT
open Arch
variable {R : Type} [CommRing R] {N : Nat}

/-- The DCT without the factor e(0): row 0 is all ones. -/
def D₀ (C : CosSeq R N) (k n : Nat) : R := C.c ((2 * n + 1) * k)

/-- The factor e(0) = r on X(0): the only multiplication outside the core. -/
def norm (N : Nat) (r : R) : Arch R := diag N (fun k => if k = 0 then .mul r else .one)

/-- A core followed by the factor e(0) computes the DCT. -/
theorem with_norm (C : CosSeq R N) (r : R) (a : Arch R) (h : a.Implements N N (D₀ C)) :
    (seq a (norm N r)).Implements N N (D C r) := by
  refine implements_of_eval _ _ _ _ ⟨h.1, trivial, h.2.1.symm⟩ rfl h.2.2.1 (fun x k hk => ?_)
  show (norm N r).eval (a.eval x) k = _
  rw [norm, eval_diag N _ _ k hk, h.eval x k hk, ← gsum_mul_left]
  apply gsum_congr; intro n _; simp only [D, D₀]
  by_cases hk0 : k = 0
  · subst hk0; simp only [if_true, Coef.val, Int.natCast_zero, Int.mul_zero, C.zero]; grind
  · simp only [if_neg hk0, Coef.val]; grind

theorem norm_cost (r : R) (hN : 0 < N) : (norm N r).mults = 1 ∧ (norm N r).adds = 0 := by
  refine ⟨?_, diag_adds _ _⟩
  rw [norm, diag_mults, gsum_single N 0 _ hN (fun i _ hi => by rw [if_neg hi]; rfl), if_pos rfl]; rfl

/-! ### Direct -/

/-- (9.46) as written: every coefficient has its own multiplier. -/
def directOf {S : Type} (N : Nat) (c : Int → S) (r : S) : Arch S :=
  seq (mat N N (fun k n => if k = 0 then .one else .mul (c ((2 * n + 1) * k)))) (norm N r)

def direct (C : CosSeq R N) (r : R) : Arch R := directOf N C.c r

theorem direct_correct (C : CosSeq R N) (r : R) : (direct C r).Implements N N (D C r) := by
  apply with_norm
  refine ⟨trivial, rfl, rfl, fun k hk n hn => ?_⟩
  simp only [toMat]; rw [if_pos ⟨hk, hn⟩]
  by_cases h : k = 0
  · subst h; simp only [if_true, Coef.val, D₀, Int.natCast_zero, Int.mul_zero, C.zero]
  · rw [if_neg h]; rfl

/-- N(N−1) + 1 multiplications and N(N−1) additions. -/
theorem direct_cost (C : CosSeq R (N + 1)) (r : R) :
    (direct C r).mults = (N + 1) * N + 1 ∧ (direct C r).adds = (N + 1) * N := by
  have hn := norm_cost (N := N + 1) r (by omega)
  simp only [direct, directOf, mults_seq, adds_seq, hn.1, hn.2, mults, adds]
  constructor
  · rw [gsum_succ_front, gsum_eq_zero (N + 1) (fun j => (if 0 = 0 then Coef.one else Coef.mul (C.c ((2 * (j : Int) + 1) * ((0 : Nat) : Int)))).isMul) (fun _ _ => rfl),
      gsum_congr N _ (fun _ => N + 1) (fun k _ => by
      rw [gsum_congr (N + 1) _ (fun _ => 1) (fun j _ => by rw [if_neg (Nat.succ_ne_zero k)]; rfl), gsum_const, Nat.mul_one]),
      gsum_const, Nat.mul_comm]; omega
  · rw [gsum_congr (N + 1) _ (fun _ => N) (fun k _ => by
      rw [gsum_congr (N + 1) _ (fun _ => 1) (fun j _ => by split <;> rfl), gsum_const]; dsimp only; omega), gsum_const]; omega

/-! ### Splitting off the even outputs (symmetry of the cosines) -/

/-- X(2k): an M-point DCT of x(n) + x(N−1−n). -/
theorem split_even {M : Nat} (C : CosSeq R (2 * M)) (x : Nat → R) (k : Nat) :
    gsum (2 * M) (fun n => D₀ C (2 * k) n * x n) = gsum M (fun n => D₀ C.halve k n * (x n + x (2 * M - 1 - n))) := by
  rw [gsum_mirror]; apply gsum_congr; intro n hn
  obtain ⟨n', h'⟩ : ∃ n', n' = 2 * M - 1 - n := ⟨_, rfl⟩
  have e1 : D₀ C (2 * k) n = D₀ C.halve k n := by simp only [D₀, CosSeq.halve]; congr 1; push_cast; grind
  have e2 : D₀ C (2 * k) n' = D₀ C.halve k n := by
    rw [← e1]; simp only [D₀]
    rw [← C.even, ← C.period k]; congr 1
    have : (n' : Int) = 2 * M - 1 - n := by omega
    rw [this]; push_cast; grind
  rw [← h', e2, e1]; grind

/-- X(2k+1): only the differences x(n) − x(N−1−n) are needed. -/
theorem split_odd {M : Nat} (C : CosSeq R (2 * M)) (x : Nat → R) (k : Nat) :
    gsum (2 * M) (fun n => D₀ C (2 * k + 1) n * x n) = gsum M (fun n => D₀ C (2 * k + 1) n * (x n - x (2 * M - 1 - n))) := by
  rw [gsum_mirror]; apply gsum_congr; intro n hn
  obtain ⟨n', h'⟩ : ∃ n', n' = 2 * M - 1 - n := ⟨_, rfl⟩
  have e2 : D₀ C (2 * k + 1) n' = - D₀ C (2 * k + 1) n := by
    simp only [D₀]; rw [← C.half, ← C.even, ← C.period (k + 1)]; congr 1
    have : (n' : Int) = 2 * M - 1 - n := by omega
    rw [this]; push_cast; grind
  rw [← h', e2]; grind

/-- Recursive even–odd architecture (core, without e(0)): butterflies, an N/2-point core on the sums, an N/2 × N/2 matrix
    on the differences. -/
def evenOddCore : Nat → (Int → R) → Arch R
  | 0, _ => diag 1 (fun _ => .one)
  | m + 1, c => seq (mirror (2 ^ m)) (seq
      (par (evenOddCore m (fun i => c (2 * i))) (full (2 ^ m) (2 ^ m) (fun k n => c ((2 * n + 1) * ((2 * k + 1 : Nat) : Int)))))
      (shuffle (2 ^ m)))

/-- The even–odd architecture; N = 8 is Fig. 9.12. -/
def evenOddOf {S : Type} (m : Nat) (c : Int → S) (r : S) : Arch S := seq (evenOddCore m c) (norm (2 ^ m) r)
def evenOdd (m : Nat) (C : CosSeq R N) (r : R) : Arch R := seq (evenOddCore m C.c) (norm N r)
theorem evenOdd_eq (m : Nat) (C : CosSeq R (2 ^ m)) (r : R) : evenOdd m C r = evenOddOf m C.c r := rfl

theorem core_one (C : CosSeq R 1) : (diag 1 (fun _ => .one) : Arch R).Implements 1 1 (D₀ C) := by
  refine ⟨trivial, rfl, rfl, fun k hk n hn => ?_⟩
  obtain rfl : k = 0 := by omega
  obtain rfl : n = 0 := by omega
  show (1 : R) = C.c _; rw [← C.zero]; congr 1

theorem evenOddCore_correct (m : Nat) : ∀ (N : Nat) (_ : N = 2 ^ m) (C : CosSeq R N),
    (evenOddCore m C.c).Implements N N (D₀ C) := by
  induction m with
  | zero => intro N hN C; subst hN; exact core_one C
  | succ m ih =>
    intro N hN C
    obtain rfl : N = 2 * 2 ^ m := by rw [hN, Nat.pow_succ]; omega
    have h := ih (2 ^ m) rfl C.halve
    have e : evenOddCore m (fun i => C.c (2 * i)) = evenOddCore m C.halve.c := rfl
    refine implements_of_eval _ _ _ _ ?_ rfl rfl (fun x k hk => ?_)
    · refine ⟨trivial, ⟨⟨by rw [e]; exact h.1, trivial⟩, trivial, ?_⟩, ?_⟩
      · show 2 * 2 ^ m = _ + _; rw [e, h.2.1]; simp only [full, nout]; omega
      · show _ + _ = 2 * 2 ^ m; rw [e, h.2.2.1]; simp only [full, nin]; omega
    show (shuffle (2 ^ m)).eval ((par _ _).eval ((mirror (2 ^ m)).eval x)) k = _
    rw [eval_shuffle _ _ k hk, e]
    rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
      rw [if_pos hp, show 2 * q / 2 = q by omega, split_even]
      simp only [eval]; rw [h.2.1, if_pos (by omega), h.eval _ q (by omega)]
      apply gsum_congr; intro n hn; rw [eval_mirror_lo _ _ n hn]
    · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega, split_odd]
      simp only [eval, full]; rw [h.2.1, h.2.2.1, if_neg (by omega), if_pos (by omega)]
      apply gsum_congr; intro n hn; rw [eval_mirror_hi _ _ n hn, Nat.add_sub_cancel_left]; rfl

/-- **The even–odd architecture computes the DCT**, for every N = 2^m. -/
theorem evenOdd_correct (m : Nat) (hN : N = 2 ^ m) (C : CosSeq R N) (r : R) : (evenOdd m C r).Implements N N (D C r) :=
  with_norm C r _ (evenOddCore_correct m N hN C)

/-- 3·mults = N² + 2 and 3·adds + 4 = N² + 3N: 22 multiplications and 28 additions for N = 8. -/
theorem evenOdd_cost (m : Nat) (hN : N = 2 ^ m) (C : CosSeq R N) (r : R) :
    3 * (evenOdd m C r).mults = N * N + 2 ∧ 3 * (evenOdd m C r).adds + 4 = N * N + 3 * N := by
  have core : ∀ m (c : Int → R), 3 * (evenOddCore m c).mults + 1 = 2 ^ m * 2 ^ m ∧
      3 * (evenOddCore m c).adds + 4 = 2 ^ m * 2 ^ m + 3 * 2 ^ m := by
    intro m; induction m with
    | zero => intro c; exact ⟨rfl, rfl⟩
    | succ m ih =>
      intro c
      have h := ih (fun i => c (2 * i))
      simp only [evenOddCore, mults_seq, mults_par, adds_seq, adds_par, (mirror_cost _).1, (mirror_cost _).2, (shuffle_cost _).1,
        (shuffle_cost _).2, (full_cost _ _ _).1, (full_cost _ _ _).2, Nat.pow_succ]
      have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
      obtain ⟨p, hp'⟩ : ∃ p, 2 ^ m = p + 1 := ⟨2 ^ m - 1, by omega⟩
      rw [hp'] at h ⊢; simp only [Nat.add_sub_cancel]
      have e1 : (p + 1) * 2 * ((p + 1) * 2) = 4 * ((p + 1) * (p + 1)) := by grind
      have e2 : (p + 1) * (p + 1) = (p + 1) * p + (p + 1) := by grind
      rw [e1]; omega
  have hn := norm_cost (N := N) r (by rw [hN]; exact Nat.pow_pos (by decide))
  have h := core m C.c
  rw [← hN] at h
  simp only [evenOdd, mults_seq, adds_seq, hn.1, hn.2]; omega

/-! ### Fast architecture: decimation in frequency -/

/-- 2cos(2n+1)θ · cos((2n+1)(2k+1)θ) splits an odd row into two rows of the N/2-point transform:
    cos((2n+1)(2k+1)θ) = [cos((2n+1)2kθ) + cos((2n+1)(2k+2)θ)] / (2cos((2n+1)θ)). -/
theorem odd_row {M : Nat} (C : CosSeq R (2 * M)) (σ : Nat → R) (hσ : C.Secants σ) (k n : Nat) (hn : n < M) :
    D₀ C (2 * k + 1) n = (D₀ C.halve k n + D₀ C.halve (k + 1) n) * σ (2 * n + 1) := by
  have h := C.prod ((2 * (n : Int) + 1) * (2 * k + 1)) (2 * n + 1)
  have hs := hσ (2 * n + 1) (by omega) (by omega)
  simp only [D₀, CosSeq.halve]
  rw [show (2 * (n : Int) + 1) * (2 * k + 1) + (2 * n + 1) = 2 * ((2 * n + 1) * ((k + 1 : Nat) : Int)) by push_cast; grind,
    show (2 * (n : Int) + 1) * (2 * k + 1) - (2 * n + 1) = 2 * ((2 * n + 1) * (k : Int)) by grind] at h
  rw [show ((2 * n + 1 : Nat) : Int) = 2 * (n : Int) + 1 by push_cast; rfl] at hs
  rw [show (2 * (n : Int) + 1) * ((2 * k + 1 : Nat) : Int) = (2 * n + 1) * (2 * k + 1) by push_cast; grind]
  grind

/-- Row M of the M-point core is 0. -/
theorem row_end {M : Nat} (C : CosSeq R M) (n : Nat) : D₀ C M n = 0 := by
  have h := C.sum_cols_aux 0
  simp only [D₀]
  have key : ∀ n : Nat, C.c ((2 * n + 1) * M) = 0 := by
    intro n; induction n with
    | zero => rw [show (2 * ((0 : Nat) : Int) + 1) * M = M by simp]; exact C.quarter
    | succ n ih =>
      rw [show (2 * ((n + 1 : Nat) : Int) + 1) * M = 2 * M + (2 * n + 1) * M by push_cast; grind, C.half, ih]; grind
  exact key n

/-- Fast core: butterflies; gains 1/(2cos) on the differences; two N/2-point cores; additions of neighbours. -/
def fastCore : Nat → (Int → R) → (Nat → R) → Arch R
  | 0, _, _ => diag 1 (fun _ => .one)
  | m + 1, c, σ => seq (mirror (2 ^ m)) (seq
      (diag (2 * 2 ^ m) (fun i => if i < 2 ^ m then .one else .mul (σ (2 * (i - 2 ^ m) + 1)))) (seq
      (par (fastCore m (fun i => c (2 * i)) (fun i => σ (2 * i))) (fastCore m (fun i => c (2 * i)) (fun i => σ (2 * i))))
      (shuffleAdd (2 ^ m))))

/-- The fast DCT; for N = 8 the transposed graph of Fig. 9.17. -/
def fastOf {S : Type} (m : Nat) (c : Int → S) (σ : Nat → S) (r : S) : Arch S := seq (fastCore m c σ) (norm (2 ^ m) r)
def fast (m : Nat) (C : CosSeq R N) (σ : Nat → R) (r : R) : Arch R := seq (fastCore m C.c σ) (norm N r)
theorem fast_eq (m : Nat) (C : CosSeq R (2 ^ m)) (σ : Nat → R) (r : R) : fast m C σ r = fastOf m C.c σ r := rfl

theorem fastCore_correct (m : Nat) : ∀ (N : Nat) (_ : N = 2 ^ m) (C : CosSeq R N) (σ : Nat → R) (_ : C.Secants σ),
    (fastCore m C.c σ).Implements N N (D₀ C) := by
  induction m with
  | zero => intro N hN C σ _; subst hN; exact core_one C
  | succ m ih =>
    intro N hN C σ hσ
    obtain rfl : N = 2 * 2 ^ m := by rw [hN, Nat.pow_succ]; omega
    have h := ih (2 ^ m) rfl C.halve _ hσ.halve
    have e : fastCore m (fun i => C.c (2 * i)) (fun i => σ (2 * i)) = fastCore m C.halve.c (fun i => σ (2 * i)) := rfl
    refine implements_of_eval _ _ _ _ ?_ rfl rfl (fun x k hk => ?_)
    · refine ⟨trivial, ⟨trivial, ⟨⟨by rw [e]; exact h.1, by rw [e]; exact h.1⟩, trivial, ?_⟩, ?_⟩, rfl⟩
      · show 2 * 2 ^ m = _ + _; rw [e, h.2.1]; omega
      · show _ + _ = 2 * 2 ^ m; rw [e, h.2.2.1]; omega
    show (shuffleAdd (2 ^ m)).eval ((par _ _).eval ((diag _ _).eval ((mirror (2 ^ m)).eval x))) k = _
    rw [e]
    have hi : ∀ q, q < 2 ^ m → (par (fastCore m C.halve.c (fun i => σ (2 * i))) (fastCore m C.halve.c (fun i => σ (2 * i)))).eval
        ((diag (2 * 2 ^ m) (fun i => if i < 2 ^ m then .one else .mul (σ (2 * (i - 2 ^ m) + 1)))).eval ((mirror (2 ^ m)).eval x)) (2 ^ m + q)
        = gsum (2 ^ m) (fun n => D₀ C.halve q n * (σ (2 * n + 1) * (x n - x (2 * 2 ^ m - 1 - n)))) := by
      intro q hq
      simp only [eval]; rw [h.2.1, h.2.2.1, if_neg (by omega), Nat.add_sub_cancel_left, h.eval _ q hq]
      apply gsum_congr; intro n hn
      rw [eval_diag _ _ _ _ (by omega), if_neg (by omega), eval_mirror_hi _ _ n hn, Nat.add_sub_cancel_left]; rfl
    rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
      rw [eval_shuffleAdd_even _ _ q (by omega), split_even]
      simp only [eval]; rw [h.2.1, if_pos (by omega), h.eval _ q (by omega)]
      apply gsum_congr; intro n hn
      rw [eval_diag _ _ _ _ (by omega), if_pos hn, eval_mirror_lo _ _ n hn]; simp only [Coef.val]; grind
    · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      rw [eval_shuffleAdd_odd _ _ q (by omega), hi q (by omega), split_odd]
      have hlast : (if q + 1 < 2 ^ m then (par (fastCore m C.halve.c (fun i => σ (2 * i))) (fastCore m C.halve.c (fun i => σ (2 * i)))).eval
          ((diag (2 * 2 ^ m) (fun i => if i < 2 ^ m then .one else .mul (σ (2 * (i - 2 ^ m) + 1)))).eval ((mirror (2 ^ m)).eval x)) (2 ^ m + q + 1) else 0)
          = gsum (2 ^ m) (fun n => D₀ C.halve (q + 1) n * (σ (2 * n + 1) * (x n - x (2 * 2 ^ m - 1 - n)))) := by
        split
        · next hq => rw [Nat.add_assoc, hi (q + 1) hq]
        · next hq =>
          symm; apply gsum_eq_zero; intro n _
          rw [show q + 1 = 2 ^ m by omega, row_end]; grind
      rw [hlast, ← gsum_add]; apply gsum_congr; intro n hn; rw [odd_row C σ hσ q n hn]; grind

/-- **The fast architecture computes the DCT**, for every N = 2^m. -/
theorem fast_correct (m : Nat) (hN : N = 2 ^ m) (C : CosSeq R N) (σ : Nat → R) (hσ : C.Secants σ) (r : R) :
    (fast m C σ r).Implements N N (D C r) := with_norm C r _ (fastCore_correct m N hN C σ hσ)

/-- 2·mults = m·N + 2 and 2·adds + 2N = 3m·N + 2: 13 multiplications and 29 additions for N = 8. -/
theorem fast_cost (m : Nat) (hN : N = 2 ^ m) (C : CosSeq R N) (σ : Nat → R) (r : R) :
    2 * (fast m C σ r).mults = m * N + 2 ∧ 2 * (fast m C σ r).adds + 2 * N = 3 * m * N + 2 := by
  have dg : ∀ M (g : Nat → R), (diag (2 * M) (fun i => if i < M then .one else .mul (g i)) : Arch R).mults = M := by
    intro M g
    rw [diag_mults, show 2 * M = M + M by omega, gsum_split, gsum_eq_zero M _ (fun i hi => by rw [if_pos hi]; rfl),
      gsum_congr M _ (fun _ => 1) (fun i _ => by rw [if_neg (by omega)]; rfl), gsum_const]; omega
  have core : ∀ m (c : Int → R) (σ : Nat → R), 2 * (fastCore m c σ).mults = m * 2 ^ m ∧
      2 * (fastCore m c σ).adds + 2 * 2 ^ m = 3 * m * 2 ^ m + 2 := by
    intro m; induction m with
    | zero => intro c σ; exact ⟨rfl, rfl⟩
    | succ m ih =>
      intro c σ
      have h := ih (fun i => c (2 * i)) (fun i => σ (2 * i))
      simp only [fastCore, mults_seq, mults_par, adds_seq, adds_par, (mirror_cost _).1, (mirror_cost _).2, (shuffleAdd_cost _).1,
        (shuffleAdd_cost _).2, dg _ (fun i => σ (2 * (i - 2 ^ m) + 1)), diag_adds, Nat.pow_succ]
      have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
      have e1 : (m + 1) * (2 ^ m * 2) = 2 * (m * 2 ^ m) + 2 * 2 ^ m := by grind
      have e2 : 3 * (m + 1) * (2 ^ m * 2) = 2 * (3 * m * 2 ^ m) + 6 * 2 ^ m := by grind
      rw [e1, e2]; omega
  have hn := norm_cost (N := N) r (by rw [hN]; exact Nat.pow_pos (by decide))
  have h := core m C.c σ
  rw [← hN] at h
  simp only [fast, mults_seq, adds_seq, hn.1, hn.2]; omega

/-! ### Fig. 9.14: the mapped 8-point architecture -/

/-- The 8-point architecture of Fig. 9.14 with rotator block ρ(cos θ, sin θ). -/
def fig914With (ρ : R → R → Arch R) (c : Int → R) : Arch R :=
  seq (mirror 4) (seq
    (par (mirror 2) (seq (rows 4 [[.one], [.zero, .zero, .zero, .one], [.zero, .one], [.zero, .zero, .one]])
      (par (ρ (c 3) (c 5)) (ρ (c 1) (c 7))))) (seq
    (par (par butterfly (ρ (c 6) (c 2)))
      -- from (A, B, C, D): A + B, A − B, C + D, C − D, A − D, B − C
      (rows 4 [[.one, .one], [.one, .neg], [.zero, .zero, .one, .one], [.zero, .zero, .one, .neg],
        [.one, .zero, .zero, .neg], [.zero, .one, .neg]])) (seq
    (rows 10 [[.one], [.zero, .one], [.zero, .zero, .one], [.zero, .zero, .zero, .one],
      [.zero, .zero, .zero, .zero, .one, .zero, .one], [.zero, .zero, .zero, .zero, .zero, .one, .zero, .neg],
      [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .one],
      [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .one]])
    (rows 8 [[.mul (c 4)], [.zero, .zero, .zero, .zero, .mul (c 4)], [.zero, .zero, .zero, .one],
      [.zero, .zero, .zero, .zero, .zero, .zero, .one], [.zero, .mul (c 4)],
      [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .one], [.zero, .zero, .one],
      [.zero, .zero, .zero, .zero, .zero, .mul (c 4)]]))))

/-- Fig. 9.14: rotators in the 3-multiplier form of Fig. 9.13(a). -/
def fig914 (C : CosSeq R 8) : Arch R := fig914With rot3 C.c

/-- With 4-multiplier rotators: 16 multiplications and 28 additions; with 3-multiplier rotators 13 and 31. -/
theorem fig914_cost (C : CosSeq R 8) : (fig914With rot C.c).mults = 16 ∧ (fig914With rot C.c).adds = 28 ∧
    (fig914 C).mults = 13 ∧ (fig914 C).adds = 31 := by
  have b : ∀ ρ, (fig914With ρ C.c).mults = (ρ (C.c 3) (C.c 5)).mults + (ρ (C.c 1) (C.c 7)).mults + (ρ (C.c 6) (C.c 2)).mults + 4 ∧
      (fig914With ρ C.c).adds = (ρ (C.c 3) (C.c 5)).adds + (ρ (C.c 1) (C.c 7)).adds + (ρ (C.c 6) (C.c 2)).adds + 22 := by
    intro ρ
    simp only [fig914With, mults_seq, mults_par, adds_seq, adds_par, (mirror_cost _).1, (mirror_cost _).2]
    simp [butterfly, rows, mults, adds, gsum, Coef.isMul, Coef.isEdge]; omega
  have h4 : ∀ a b : R, (rot a b).mults = 4 ∧ (rot a b).adds = 2 := fun _ _ => ⟨rfl, rfl⟩
  have h3 : ∀ a b : R, (rot3 a b).mults = 3 ∧ (rot3 a b).adds = 3 := fun _ _ => ⟨rfl, rfl⟩
  simp only [fig914, (b _).1, (b _).2, (h4 _ _).1, (h4 _ _).2, (h3 _ _).1, (h3 _ _).2, and_self]

/-- **The hierarchical mapping**: Fig. 9.14 is reached by replacing the three rotators one after the other, each in its
    context (`Arch.Derives`). -/
theorem fig914_derives (c : Int → R) : Derives (fig914With rot c) (fig914With rot3 c) := by
  let pre : Arch R := rows 4 [[.one], [.zero, .zero, .zero, .one], [.zero, .one], [.zero, .zero, .one]]
  refine .step (.step (.step (.refl _)
    (.mk (.seqR _ (.seqL (.parR _ (.seqR pre (.parL .hole _))) _)) _ _ (rot_eq_rot3 (c 3) (c 5))))
    (.mk (.seqR _ (.seqL (.parR _ (.seqR pre (.parR _ .hole))) _)) _ _ (rot_eq_rot3 (c 1) (c 7))))
    (.mk (.seqR _ (.seqR _ (.seqL (.parL (.parR _ .hole) _) _))) _ _ (rot_eq_rot3 (c 6) (c 2)))

/-- Reduction of cos(aπ/16) to the first quadrant: sign and index. -/
def sg (a : Int) : R := if a % 32 ≤ 8 ∨ 24 < a % 32 then 1 else -1
def ix (a : Int) : Int :=
  if a % 32 ≤ 8 then a % 32 else if a % 32 ≤ 16 then 16 - a % 32 else if a % 32 ≤ 24 then a % 32 - 16 else 32 - a % 32

theorem reduce (C : CosSeq R 8) (a : Nat) : C.c a = sg a * C.c (ix a) := by
  have h1 : C.c a = C.c ((a : Int) % 32) := by
    rw [← C.period (a / 32) ((a : Int) % 32)]; congr 1; omega
  rw [h1]; simp only [sg, ix]
  have hh := C.half; have hs := C.half_sub; have he := C.even
  generalize (a : Int) % 32 = m
  by_cases m1 : m ≤ 8
  · rw [if_pos (Or.inl m1), if_pos m1]; grind
  rw [if_neg m1]
  by_cases m2 : m ≤ 16
  · rw [if_neg (by omega), if_pos m2]
    have := hs (16 - m); rw [show (2 * ((8 : Nat) : Int) - (16 - m)) = m by omega] at this; rw [this]; grind
  rw [if_neg m2]
  by_cases m3 : m ≤ 24
  · rw [if_neg (by omega), if_pos m3]
    have := hh (m - 16); rw [show (2 * ((8 : Nat) : Int) + (m - 16)) = m by omega] at this; rw [this]; grind
  · rw [if_pos (by omega), if_neg m3, ← he (32 - m)]; have h := C.period 1 (-(32 - m))
    rw [show 4 * ((8 : Nat) : Int) * ((1 : Nat) : Int) + -(32 - m) = m by omega] at h; rw [h]; grind

theorem fig914With_rot (C : CosSeq R 8) (x : Nat → R) (k : Nat) (hk : k < 8) :
    (fig914With rot C.c).eval x k = gsum 8 (fun n => D C (C.c 4) k n * x n) := by
  have hq := C.quarter
  have hz := C.zero
  have h2 : 2 * (C.c 4 * C.c 4) = 1 := quarter_sq (M := 4) C
  have fold : ∀ n : Nat, C.c ((2 * (n : Int) + 1) * k) = sg ((2 * (n : Int) + 1) * k) * C.c (ix ((2 * (n : Int) + 1) * k)) := by
    intro n; have := reduce C ((2 * n + 1) * k); push_cast at this; exact this
  -- 2·c₄·c_a = c(4 + a) + c(4 − a)
  have p1 : 2 * C.c 4 * C.c 1 = C.c 5 + C.c 3 := C.prod 4 1
  have p3 : 2 * C.c 4 * C.c 3 = C.c 7 + C.c 1 := C.prod 4 3
  have p5 : 2 * C.c 4 * C.c 5 = - C.c 7 + C.c 1 := by
    have := C.prod 4 5; rw [show C.c (4 + 5) = - C.c 7 from C.half_sub 7, show C.c (4 - 5) = C.c 1 from C.even 1] at this; exact this
  have p7 : 2 * C.c 4 * C.c 7 = - C.c 5 + C.c 3 := by
    have := C.prod 4 7; rw [show C.c (4 + 7) = - C.c 5 from C.half_sub 5, show C.c (4 - 7) = C.c 3 from C.even 3] at this; exact this
  have two : ∀ u v : R, 2 * u = 2 * v → u = v := fun u v h => by
    have : (C.c 4 * C.c 4) * (2 * u) = (C.c 4 * C.c 4) * (2 * v) := by rw [h]
    grind
  have r1 : C.c 4 * (C.c 3 + C.c 5) = C.c 1 := two _ _ (by grind)
  have r3 : C.c 4 * (C.c 1 + C.c 7) = C.c 3 := two _ _ (by grind)
  have r5 : C.c 4 * (C.c 1 - C.c 7) = C.c 5 := two _ _ (by grind)
  have r7 : C.c 4 * (C.c 3 - C.c 5) = C.c 7 := two _ _ (by grind)
  clear p1 p3 p5 p7 two
  simp only [D, fold]
  clear fold
  generalize C.c = c at *
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [fig914With, mirror, butterfly, rot, rows, eval, nin, nout, gsum, Coef.val, sg, ix]
    grind

/-- **Fig. 9.14 computes the 8-point DCT** (9.46) with 13 multiplications; r = 1/√2 is cos(π/4). -/
theorem fig914_correct (C : CosSeq R 8) : (fig914 C).Implements 8 8 (D C (C.c 4)) := by
  refine implements_of_eval _ _ _ _ ?_ rfl rfl (fun x k hk => ?_)
  · simp [fig914, fig914With, Lin, mirror, butterfly, rot3, xc3, swap2, rows, nin, nout]
  · rw [show (fig914 C).eval x k = (fig914With rot C.c).eval x k by rw [(fig914_derives C.c).sound.2.2]; rfl]
    exact fig914With_rot C x k hk

/-! ### The inverse DCT by transposition -/

/-- **Any DCT architecture, transposed, is an inverse DCT architecture** with the same number of multiplications: scale by
    2/N and run it backwards. For Fig. 9.14 this is an 8-point IDCT with 13 multiplications (p. 277). -/
theorem idct_of_dct (C : CosSeq R N) (r ν : R) (hr : 2 * (r * r) = 1) (hν : gsum N (fun _ => (1 : R)) * ν = 1) (hR : C.Regular)
    (a : Arch R) (h : a.Implements N N (D C r)) :
    a.transpose.mults = a.mults ∧ ∀ (x : Nat → R) (n : Nat), n < N → a.transpose.eval (fun k => 2 * ν * a.eval x k) n = x n :=
  ⟨mults_transpose a, fun x n hn => (orth C r ν hr hν hR).inverse_by_transposition a h x n hn⟩

end DCT
end DSP
