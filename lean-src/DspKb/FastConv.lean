/-
  Part 27: fast convolution, Parhi Ch. 8 (printed p. 227–251 [pdf 242–266]): the Cook–Toom algorithm and its
  modified form (§8.2), the Winograd algorithm and its modified form (§8.3), iterated convolution (§8.4), cyclic
  convolution (§8.5) and design by inspection (§8.6).

  Normal form. Every fast convolution algorithm of the chapter is a *bilinear algorithm* s = C·diag(A h)·(D x)
  (eq. 8.19, s = CHDx): m products of a pre-added coefficient combination (A h)ᵢ (precomputed, H) and a pre-added
  data combination (D x)ᵢ, then post-additions C. `FC` holds (A, D, C) with rational entries; `FC.Valid τ` is the
  finite trilinear identity Σᵢ C(k,i)·A(i,a)·D(i,b) = τ(k,a,b), where τ is the target convolution (linear: [a+b = k];
  cyclic: [a+b ≡ k mod n]). `FC.eval_correct`: a valid algorithm computes the target for ALL h and x. Concrete
  instances are checked by `decide +kernel` (exact rational arithmetic, evaluated by the kernel).

  Cook–Toom (§8.2). `cookToom N L β` builds A, D from the Vandermonde rows βᵢᵃ and C from the coefficients of the
  Lagrange basis polynomials (8.3), (8.5). `cookToom_valid`: for ANY L + N − 1 distinct rational points the algorithm
  computes the N × L linear convolution with L + N − 1 multiplications. The proof is the Lagrange identity
  Σᵢ βᵢᵉ·Lᵢ(p) = pᵉ (e < n), from "a polynomial of degree < n with n distinct roots is zero" (`coeff_zero_of_roots`,
  synthetic division). `modCookToom_valid`: Algorithm 8.2.2 (L + N − 2 points plus the product h_{N−1}x_{L−1}).

  Winograd (§8.3). Polynomials `RPoly` (coefficient sequences, Cauchy product) form a commutative ring
  (`Lean.Grind.CommRing` instance, so `grind` does ring algebra on them). `crt_poly` (Theorem 8.3.2): with
  mᵢMᵢ = m, mⱼ | Mᵢ (j ≠ i) and Bézout NᵢMᵢ + nᵢmᵢ = 1 (8.37), Σᵢ sᵢNᵢMᵢ ≡ s (mod m) whenever s ≡ sᵢ (mod mᵢ).
  `winograd_correct` (Algorithm 8.3.1): if deg m > deg(h x) and m is monic, any r of degree < deg m with
  r ≡ Σᵢ sᵢNᵢMᵢ (mod m), sᵢ ≡ hᵢxᵢ (mod mᵢ), hᵢ ≡ h, xᵢ ≡ x (mod mᵢ), equals h·x.
  `modWinograd_correct` (Algorithm 8.3.2): with deg m = deg(h x), h·x = r + h_{N−1}x_{L−1}·m.

  Book instances, all checked: Examples 8.2.1–8.2.4 (matrices (8.11), (8.16), (8.28), (8.33)), 8.3.3 (8.53),
  8.3.4 (8.61) with their CRT tables, 8.4.1 (iterated 4 × 4 from 2 × 2, built by `FC.nest`, 9 multiplications),
  8.5.1 (cyclic 4 × 4, (8.74)), 8.5.2 (3 × 3 linear from cyclic, (8.79)), 8.6.1 (inspection, (8.82)), and (8.2).
  `nest_valid`: nesting two valid linear-convolution algorithms (§8.4) is valid, for all sizes.
-/
import DspKb.Convolution

namespace DSP
namespace FastConv

/-! ## Rational finite sums -/

/-- Σ_{k < n} f(k) over ℚ. -/
def rsum (n : Nat) (f : Nat → Rat) : Rat := ((List.range n).map f).sum

@[simp] theorem rsum_zero (f : Nat → Rat) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → Rat) : rsum (n + 1) f = rsum n f + f n := by
  simp [rsum, List.range_succ, List.sum_append, Rat.add_zero]

theorem rsum_congr (n : Nat) (f g : Nat → Rat) (h : ∀ k, k < n → f k = g k) : rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem rsum_add (n : Nat) (f g : Nat → Rat) : rsum n (fun k => f k + g k) = rsum n f + rsum n g := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_neg (n : Nat) (f : Nat → Rat) : rsum n (fun k => - f k) = - rsum n f := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) : rsum n (fun k => c * f k) = c * rsum n f := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) : rsum n (fun k => f k * c) = rsum n f * c := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_eq_zero (n : Nat) (f : Nat → Rat) (h : ∀ k, k < n → f k = 0) : rsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]; grind

theorem rsum_swap (a b : Nat) (f : Nat → Nat → Rat) :
    rsum a (fun i => rsum b (fun j => f i j)) = rsum b (fun j => rsum a (fun i => f i j)) := by
  induction a with
  | zero => simp only [rsum_zero]; exact (rsum_eq_zero b _ (fun _ _ => rfl)).symm
  | succ a ih => rw [rsum_succ, ih, ← rsum_add]; congr 1; funext j; rw [rsum_succ]

theorem rsum_succ_front (n : Nat) (f : Nat → Rat) : rsum (n + 1) f = f 0 + rsum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [rsum_succ, rsum_zero]; grind
  | succ n ih => rw [rsum_succ, ih, rsum_succ]; grind

/-- A sum with a single nonzero term. -/
theorem rsum_single (n k : Nat) (f : Nat → Rat) (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = 0) :
    rsum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ]
    by_cases hkn : k = n
    · subst hkn; rw [rsum_eq_zero _ _ (fun i hi => h i (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun i hi hik => h i (by omega) hik), h n (by omega) (fun e => hkn e.symm)]; grind

/-- Σ_{i<n} [i = k]·f(i) = [k < n]·f(k). -/
theorem rsum_ite_eq (n k : Nat) (f : Nat → Rat) :
    rsum n (fun i => if i = k then f i else 0) = if k < n then f k else 0 := by
  split
  · rw [rsum_single n k _ (by assumption) (fun i _ hik => by simp [hik])]; simp
  · exact rsum_eq_zero _ _ (fun i hi => by rw [if_neg (by omega)])

/-! ## Bilinear algorithms: the normal form s = C·diag(A h)·(D x) -/

/-- A fast convolution algorithm in normal form: N coefficients, L data samples, n outputs, m multiplications. -/
structure FC where
  N : Nat
  L : Nat
  n : Nat
  m : Nat
  A : Nat → Nat → Rat
  D : Nat → Nat → Rat
  C : Nat → Nat → Rat

namespace FC
variable (F : FC)

/-- Precomputed coefficient combinations Hᵢ = Σₐ A(i,a)·hₐ (the diagonal of H in (8.19)). -/
def H (h : Nat → Rat) (i : Nat) : Rat := rsum F.N (fun a => F.A i a * h a)
/-- Pre-added data Xᵢ = Σ_b D(i,b)·x_b. -/
def X (x : Nat → Rat) (i : Nat) : Rat := rsum F.L (fun b => F.D i b * x b)
/-- Output k: Σᵢ C(k,i)·Hᵢ·Xᵢ, i.e. m general multiplications then post-additions. -/
def eval (h x : Nat → Rat) (k : Nat) : Rat := rsum F.m (fun i => F.C k i * (F.H h i * F.X x i))

/-- The trilinear tensor of the algorithm: coefficient of hₐx_b in output k. -/
def tensor (k a b : Nat) : Rat := rsum F.m (fun i => F.C k i * F.A i a * F.D i b)

/-- The algorithm computes the bilinear map τ (τ(k,a,b) = coefficient of hₐx_b in output k). -/
def Valid (τ : Nat → Nat → Nat → Rat) : Prop := ∀ k < F.n, ∀ a < F.N, ∀ b < F.L, F.tensor k a b = τ k a b

/-- Boolean check of `Valid`, for `decide +kernel`. -/
def check (τ : Nat → Nat → Nat → Rat) : Bool :=
  (List.range F.n).all fun k => (List.range F.N).all fun a => (List.range F.L).all fun b =>
    F.tensor k a b == τ k a b

theorem valid_of_check (τ : Nat → Nat → Nat → Rat) (h : F.check τ = true) : F.Valid τ := by
  intro k hk a ha b hb
  simp only [check, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h k hk a ha b hb

/-- **A valid algorithm computes its target for every h and x.** -/
theorem eval_correct (τ : Nat → Nat → Nat → Rat) (hv : F.Valid τ) (h x : Nat → Rat) (k : Nat) (hk : k < F.n) :
    F.eval h x k = rsum F.N (fun a => rsum F.L (fun b => τ k a b * h a * x b)) := by
  have e1 : F.eval h x k = rsum F.m (fun i => rsum F.N (fun a => rsum F.L (fun b =>
      F.C k i * F.A i a * F.D i b * h a * x b))) := by
    simp only [eval, H, X]; apply rsum_congr; intro i _
    rw [← rsum_mul_right, ← rsum_mul_left]; apply rsum_congr; intro a _
    rw [← rsum_mul_left, ← rsum_mul_left]; apply rsum_congr; intro b _; grind
  rw [e1, rsum_swap]; apply rsum_congr; intro a ha
  rw [rsum_swap]; apply rsum_congr; intro b hb
  rw [← hv k hk a ha b hb, tensor, ← rsum_mul_right, ← rsum_mul_right]

end FC

/-- Linear convolution target (8.4), (8.17): sₖ = Σ_{a+b=k} hₐx_b. -/
def linT (k a b : Nat) : Rat := if a + b = k then 1 else 0

/-- Cyclic convolution target (8.65), (8.66): sₖ = Σ_{a+b ≡ k (mod n)} hₐx_b. -/
def cycT (n : Nat) (k a b : Nat) : Rat := if (a + b) % n = k then 1 else 0

/-- The N × L linear convolution sₖ = Σₐ hₐ·x_{k−a}. -/
def linConv (N L : Nat) (h x : Nat → Rat) (k : Nat) : Rat :=
  rsum N (fun a => rsum L (fun b => if a + b = k then h a * x b else 0))

theorem eval_linConv (F : FC) (hv : F.Valid linT) (h x : Nat → Rat) (k : Nat) (hk : k < F.n) :
    F.eval h x k = linConv F.N F.L h x k := by
  rw [F.eval_correct linT hv h x k hk]; apply rsum_congr; intro a _; apply rsum_congr; intro b _
  simp only [linT]; split <;> grind

/-- An N × L linear convolution algorithm: n = N + L − 1 outputs and the linear target. -/
def FC.LinValid (F : FC) : Prop := F.n = F.N + F.L - 1 ∧ F.Valid linT

/-! ## Polynomials as coefficient lists, synthetic division and Lagrange interpolation -/

theorem rpow_add (q : Rat) (a b : Nat) : q ^ (a + b) = q ^ a * q ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- A polynomial as its coefficient list, lowest degree first. -/
abbrev PL := List Rat

/-- Coefficient of pᵏ. -/
def coef (f : PL) (k : Nat) : Rat := f.getD k 0

/-- Evaluation (Horner). -/
def peval : PL → Rat → Rat
  | [], _ => 0
  | a :: f, x => a + x * peval f x

@[simp] theorem coef_nil (k : Nat) : coef [] k = 0 := by simp [coef]
@[simp] theorem coef_cons_zero (a : Rat) (f : PL) : coef (a :: f) 0 = a := rfl
@[simp] theorem coef_cons_succ (a : Rat) (f : PL) (k : Nat) : coef (a :: f) (k + 1) = coef f k := by simp [coef]

theorem coef_of_length_le (f : PL) (k : Nat) (h : f.length ≤ k) : coef f k = 0 := by
  simp [coef, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Synthetic division by p − β: f(p) = (p − β)·q(p) + f(β). -/
def sdiv : PL → Rat → PL
  | [], _ => []
  | [_], _ => []
  | _ :: g :: f, β => peval (g :: f) β :: sdiv (g :: f) β

theorem sdiv_length (f : PL) (β : Rat) : (sdiv f β).length = f.length - 1 := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    match f, ih with
    | [], _ => rfl
    | g :: f, ih => simp only [sdiv, List.length_cons] at ih ⊢; omega

/-- Coefficients of the division: fₖ = q_{k−1} − β·qₖ (with q₋₁ = f(β)). -/
theorem coef_sdiv (β : Rat) : ∀ (f : PL) (k : Nat),
    coef f k = (if k = 0 then peval f β else coef (sdiv f β) (k - 1)) - β * coef (sdiv f β) k
  | [], k => by cases k <;> simp [sdiv, peval] <;> grind
  | [a], k => by cases k <;> simp [sdiv, peval] <;> grind
  | a :: g :: f, 0 => by simp only [sdiv, peval, if_true, coef_cons_zero]; grind
  | a :: g :: f, k + 1 => by
    have ih := coef_sdiv β (g :: f) k
    simp only [sdiv, coef_cons_succ, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k)]
    cases k with
    | zero => simp only [if_true, coef_cons_zero] at ih ⊢; exact ih
    | succ k => simp only [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, coef_cons_succ] at ih ⊢; exact ih

theorem peval_sdiv (β x : Rat) : ∀ f : PL, peval f x = (x - β) * peval (sdiv f β) x + peval f β
  | [] => by simp [sdiv, peval] <;> grind
  | [a] => by simp [sdiv, peval] <;> grind
  | a :: g :: f => by
    have ih := peval_sdiv β x (g :: f)
    simp only [sdiv, peval] at ih ⊢
    rw [ih]; grind

/-- **A polynomial of degree < n that vanishes at n distinct points is zero** (all coefficients vanish). -/
theorem coeff_zero_of_roots : ∀ (n : Nat) (β : Nat → Rat), (∀ i j, i < n → j < n → i ≠ j → β i ≠ β j) →
    ∀ f : PL, f.length ≤ n → (∀ j, j < n → peval f (β j) = 0) → ∀ k, coef f k = 0
  | 0, _, _, f, hl, _, k => by
    have : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp
  | n + 1, β, hd, f, hl, hr, k => by
    have hq : ∀ k, coef (sdiv f (β n)) k = 0 := by
      apply coeff_zero_of_roots n β (fun i j hi hj hij => hd i j (by omega) (by omega) hij)
      · rw [sdiv_length]; omega
      · intro j hj
        have h1 := peval_sdiv (β n) (β j) f
        rw [hr j (by omega), hr n (by omega)] at h1
        have hne : β j - β n ≠ 0 := by
          have := hd j n (by omega) (by omega) (by omega); grind
        rcases Rat.mul_eq_zero.mp (by grind : (β j - β n) * peval (sdiv f (β n)) (β j) = 0) with h | h
        · exact absurd h hne
        · exact h
    rw [coef_sdiv (β n) f k, hq k, hr n (by omega)]
    split <;> grind

/-- Pointwise sum (padding with zeros). -/
def padd : PL → PL → PL
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: padd f g

theorem coef_padd : ∀ (f g : PL) (k : Nat), coef (padd f g) k = coef f k + coef g k
  | [], g, k => by simp [padd] <;> grind
  | a :: f, [], k => by simp [padd] <;> grind
  | a :: f, b :: g, 0 => by simp [padd]
  | a :: f, b :: g, k + 1 => by simp only [padd, coef_cons_succ]; exact coef_padd f g k

theorem peval_padd : ∀ (f g : PL) (x : Rat), peval (padd f g) x = peval f x + peval g x
  | [], g, x => by simp [padd, peval] <;> grind
  | a :: f, [], x => by simp [padd, peval] <;> grind
  | a :: f, b :: g, x => by simp only [padd, peval]; rw [peval_padd f g x]; grind

theorem padd_length : ∀ (f g : PL), (padd f g).length = max f.length g.length
  | [], g => by simp [padd]
  | a :: f, [] => by simp [padd]
  | a :: f, b :: g => by simp only [padd, List.length_cons]; rw [padd_length f g]; omega

/-- Scalar multiple. -/
def pscale (c : Rat) (f : PL) : PL := f.map (c * ·)

theorem coef_pscale (c : Rat) (f : PL) (k : Nat) : coef (pscale c f) k = c * coef f k := by
  simp only [coef, pscale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases f[k]? <;> simp <;> grind

theorem peval_pscale (c : Rat) : ∀ (f : PL) (x : Rat), peval (pscale c f) x = c * peval f x
  | [], x => by simp [pscale, peval] <;> grind
  | a :: f, x => by
    have ih := peval_pscale c f x
    simp only [pscale, List.map_cons, peval] at ih ⊢; rw [ih]; grind

theorem pscale_length (c : Rat) (f : PL) : (pscale c f).length = f.length := by simp [pscale]

/-- Multiply by the linear factor (p − β). -/
def pmulLin (β : Rat) (f : PL) : PL := padd (0 :: f) (pscale (-β) f)

theorem peval_pmulLin (β : Rat) (f : PL) (x : Rat) : peval (pmulLin β f) x = (x - β) * peval f x := by
  simp only [pmulLin, peval_padd, peval_pscale, peval]; grind

theorem pmulLin_length (β : Rat) (f : PL) : (pmulLin β f).length = f.length + 1 := by
  simp only [pmulLin, padd_length, List.length_cons, pscale_length]; omega

/-- Product over a list of rationals. -/
def rprod : List Rat → Rat
  | [] => 1
  | a :: l => a * rprod l

theorem rprod_eq_zero (l : List Rat) (h : (0 : Rat) ∈ l) : rprod l = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h; simp only [rprod]
    rcases h with h | h
    · rw [← h]; grind
    · rw [ih h]; grind

theorem rprod_ne_zero (l : List Rat) (h : ∀ a ∈ l, a ≠ 0) : rprod l ≠ 0 := by
  induction l with
  | nil => simp [rprod]
  | cons a l ih =>
    simp only [rprod]; intro h0
    rcases Rat.mul_eq_zero.mp h0 with h1 | h1
    · exact h a (by simp) h1
    · exact ih (fun b hb => h b (by simp [hb])) h1

/-- Π (p − r) over a list of roots. -/
def prodLin (rs : List Rat) : PL := rs.foldr pmulLin [1]

theorem peval_prodLin (rs : List Rat) (x : Rat) : peval (prodLin rs) x = rprod (rs.map (x - ·)) := by
  induction rs with
  | nil => simp [prodLin, peval, rprod] <;> grind
  | cons r rs ih => simp only [prodLin, List.foldr_cons] at ih ⊢; rw [peval_pmulLin, ih]; rfl

theorem prodLin_length (rs : List Rat) : (prodLin rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [prodLin, List.foldr_cons] at ih ⊢; rw [pmulLin_length, ih]; rfl

/-- The other interpolation points β_l, l < n, l ≠ i. -/
def others (n : Nat) (β : Nat → Rat) (i : Nat) : List Rat := ((List.range n).filter (fun l => l ≠ i)).map β

theorem others_length (n : Nat) (β : Nat → Rat) (i : Nat) (hi : i < n) : (others n β i).length = n - 1 := by
  simp only [others, List.length_map]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : i = n
    · subst h
      rw [List.filter_eq_self.mpr (fun a ha => by simp at ha; simp; omega)]
      simp
    · have e := ih (by omega)
      have hn : (List.filter (fun l => decide (l ≠ i)) [n]).length = 1 := by
        simp [List.filter, show n ≠ i from fun e => h e.symm]
      rw [hn]; omega

theorem mem_others (n : Nat) (β : Nat → Rat) (i j : Nat) (hj : j < n) (hij : j ≠ i) : β j ∈ others n β i := by
  simp only [others, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨j, ⟨hj, by simpa using hij⟩, rfl⟩

theorem not_mem_others (n : Nat) (β : Nat → Rat) (hd : ∀ i j, i < n → j < n → i ≠ j → β i ≠ β j) (i : Nat)
    (hi : i < n) : β i ∉ others n β i := by
  simp only [others, List.mem_map, List.mem_filter, List.mem_range]
  rintro ⟨l, ⟨hl, hli⟩, he⟩
  exact hd l i hl hi (by simpa using hli) he

/-- The Lagrange basis polynomial Lᵢ(p) = Π_{l≠i} (p − β_l)/(βᵢ − β_l) (8.3). -/
def lagr (n : Nat) (β : Nat → Rat) (i : Nat) : PL :=
  pscale (rprod ((others n β i).map (β i - ·)))⁻¹ (prodLin (others n β i))

theorem lagr_length (n : Nat) (β : Nat → Rat) (i : Nat) (hi : i < n) : (lagr n β i).length = n := by
  simp only [lagr, pscale_length, prodLin_length, others_length n β i hi]; omega

/-- Lᵢ(βⱼ) = δᵢⱼ. -/
theorem peval_lagr (n : Nat) (β : Nat → Rat) (hd : ∀ i j, i < n → j < n → i ≠ j → β i ≠ β j) (i j : Nat)
    (hi : i < n) (hj : j < n) : peval (lagr n β i) (β j) = if i = j then 1 else 0 := by
  simp only [lagr, peval_pscale, peval_prodLin]
  split
  · next h =>
    subst h
    apply Rat.inv_mul_cancel
    apply rprod_ne_zero
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    intro h0
    apply not_mem_others n β hd i hi
    have : β i = r := by grind
    rw [this]; exact hr
  · next h =>
    rw [rprod_eq_zero ((others n β i).map (β j - ·))]
    · grind
    · simp only [List.mem_map]
      exact ⟨β j, mem_others n β i j hj (fun e => h e.symm), Rat.sub_self⟩


/-- Σ_{i<n} cᵢ·Pᵢ. -/
def pcomb : Nat → (Nat → Rat) → (Nat → PL) → PL
  | 0, _, _ => []
  | n + 1, c, P => padd (pcomb n c P) (pscale (c n) (P n))

theorem coef_pcomb (n : Nat) (c : Nat → Rat) (P : Nat → PL) (k : Nat) :
    coef (pcomb n c P) k = rsum n (fun i => c i * coef (P i) k) := by
  induction n with
  | zero => simp [pcomb]
  | succ n ih => rw [pcomb, coef_padd, ih, coef_pscale, rsum_succ]

theorem peval_pcomb (n : Nat) (c : Nat → Rat) (P : Nat → PL) (x : Rat) :
    peval (pcomb n c P) x = rsum n (fun i => c i * peval (P i) x) := by
  induction n with
  | zero => simp [pcomb, peval]
  | succ n ih => rw [pcomb, peval_padd, ih, peval_pscale, rsum_succ]

theorem pcomb_length (n B : Nat) (c : Nat → Rat) (P : Nat → PL) (h : ∀ i, i < n → (P i).length ≤ B) :
    (pcomb n c P).length ≤ B := by
  induction n with
  | zero => simp [pcomb]
  | succ n ih =>
    rw [pcomb, padd_length, pscale_length]
    have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

/-- The monomial pᵉ. -/
def mono : Nat → PL
  | 0 => [1]
  | e + 1 => 0 :: mono e

theorem coef_mono (e k : Nat) : coef (mono e) k = if k = e then 1 else 0 := by
  induction e generalizing k with
  | zero => cases k <;> simp [mono, coef]
  | succ e ih => cases k <;> simp [mono, ih]

theorem peval_mono (e : Nat) (x : Rat) : peval (mono e) x = x ^ e := by
  induction e with
  | zero => simp [mono, peval]; grind
  | succ e ih => simp only [mono, peval, ih, Rat.pow_succ]; grind

theorem mono_length (e : Nat) : (mono e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [mono, ih]

/-- **Lagrange identity**: for e < n, Σᵢ βᵢᵉ·Lᵢ(p) = pᵉ, coefficient by coefficient. -/
theorem lagrange_coef (n : Nat) (β : Nat → Rat) (hd : ∀ i j, i < n → j < n → i ≠ j → β i ≠ β j) (e : Nat)
    (he : e < n) (k : Nat) : rsum n (fun i => β i ^ e * coef (lagr n β i) k) = if k = e then 1 else 0 := by
  let Q := padd (pcomb n (fun i => β i ^ e) (lagr n β)) (pscale (-1) (mono e))
  have hz := coeff_zero_of_roots n β hd Q (by
      simp only [Q, padd_length, pscale_length, mono_length]
      have := pcomb_length n n (fun i => β i ^ e) (lagr n β) (fun i hi => by rw [lagr_length n β i hi]; exact Nat.le_refl n)
      omega)
    (by
      intro j hj
      simp only [Q, peval_padd, peval_pscale, peval_pcomb, peval_mono]
      rw [rsum_single n j _ hj (fun i hi hij => by rw [peval_lagr n β hd i j hi hj, if_neg hij]; grind),
        peval_lagr n β hd j j hj hj, if_pos rfl]
      grind) k
  simp only [Q, coef_padd, coef_pscale, coef_pcomb, coef_mono] at hz
  split <;> (rename_i h; simp only [h, if_true, if_false] at hz; grind)

/-! ## The Cook–Toom algorithm (§8.2, Algorithm 8.2.1) -/

/-- Cook–Toom for N × L linear convolution at the L + N − 1 points β₀ … β_{L+N−2}: H_i = h(βᵢ), X_i = x(βᵢ),
    and s(p) = Σᵢ h(βᵢ)x(βᵢ)·Lᵢ(p) (8.5). -/
def cookToom (N L : Nat) (β : Nat → Rat) : FC where
  N := N
  L := L
  n := N + L - 1
  m := N + L - 1
  A i a := β i ^ a
  D i b := β i ^ b
  C k i := coef (lagr (N + L - 1) β i) k

/-- Points β₀ … β_{n−1} are pairwise distinct. -/
def Distinct (n : Nat) (β : Nat → Rat) : Prop := ∀ i j, i < n → j < n → i ≠ j → β i ≠ β j

def distinctB (n : Nat) (β : Nat → Rat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => i == j || β i != β j

theorem distinct_of_check (n : Nat) (β : Nat → Rat) (h : distinctB n β = true) : Distinct n β := by
  intro i j hi hj hij
  simp only [distinctB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact (h i hi j hj).resolve_left hij

/-- **Cook–Toom is correct for every choice of L + N − 1 distinct points**, with L + N − 1 multiplications
    (instead of N·L). -/
theorem cookToom_valid (N L : Nat) (β : Nat → Rat) (hd : Distinct (N + L - 1) β) :
    (cookToom N L β).LinValid := by
  refine ⟨rfl, ?_⟩
  intro k _ a ha b hb
  simp only [FC.tensor, cookToom, linT] at ha hb ⊢
  have hl := lagrange_coef (N + L - 1) β hd (a + b) (by omega) k
  have e : (if a + b = k then (1 : Rat) else 0) = if k = a + b then 1 else 0 := by
    by_cases h : a + b = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  rw [e, ← hl]; apply rsum_congr; intro i _; rw [rpow_add]; grind

theorem cookToom_mults (N L : Nat) (β : Nat → Rat) : (cookToom N L β).m = N + L - 1 := rfl

/-- Cook–Toom computes s = h ∗ x for every h, x. -/
theorem cookToom_correct (N L : Nat) (β : Nat → Rat) (hd : Distinct (N + L - 1) β) (h x : Nat → Rat) (k : Nat)
    (hk : k < N + L - 1) : (cookToom N L β).eval h x k = linConv N L h x k :=
  eval_linConv _ (cookToom_valid N L β hd).2 h x k hk

/-! ## Modified Cook–Toom (Algorithm 8.2.2) -/

/-- Modified Cook–Toom: L + N − 2 points for s′(p) = s(p) − h_{N−1}x_{L−1}p^{L+N−2} (8.20), plus the product
    h_{N−1}x_{L−1} itself (multiplication number L + N − 2). -/
def modCookToom (N L : Nat) (β : Nat → Rat) : FC where
  N := N
  L := L
  n := N + L - 1
  m := N + L - 1
  A i a := if i < N + L - 2 then β i ^ a else if a = N - 1 then 1 else 0
  D i b := if i < N + L - 2 then β i ^ b else if b = L - 1 then 1 else 0
  C k i := if i < N + L - 2 then coef (lagr (N + L - 2) β i) k
    else (if k = N + L - 2 then 1 else 0) - rsum (N + L - 2) (fun l => coef (lagr (N + L - 2) β l) k * β l ^ (N + L - 2))

/-- **Modified Cook–Toom is correct for every choice of L + N − 2 distinct points** (N, L ≥ 1). -/
theorem modCookToom_valid (N L : Nat) (hN : 1 ≤ N) (hL : 1 ≤ L) (β : Nat → Rat) (hd : Distinct (N + L - 2) β) :
    (modCookToom N L β).LinValid := by
  refine ⟨rfl, ?_⟩
  intro k _ a ha b hb
  simp only [modCookToom] at ha hb
  simp only [FC.tensor, modCookToom, linT]
  rw [show N + L - 1 = (N + L - 2) + 1 by omega, rsum_succ, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _),
    if_neg (Nat.lt_irrefl _)]
  rw [rsum_congr _ _ (fun i => β i ^ (a + b) * coef (lagr (N + L - 2) β i) k)
    (fun i hi => by simp only [if_pos hi]; rw [rpow_add]; grind)]
  have e : (if a + b = k then (1 : Rat) else 0) = if k = a + b then 1 else 0 := by
    by_cases h : a + b = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  rw [e]
  by_cases hab : a = N - 1 ∧ b = L - 1
  · obtain ⟨rfl, rfl⟩ := hab
    rw [show N - 1 + (L - 1) = N + L - 2 by omega, if_pos rfl, if_pos rfl]
    rw [rsum_congr _ _ (fun l => coef (lagr (N + L - 2) β l) k * β l ^ (N + L - 2)) (fun i _ => by grind)]
    grind
  · rw [lagrange_coef (N + L - 2) β hd (a + b) (by omega) k]
    have : (if a = N - 1 then (1 : Rat) else 0) * (if b = L - 1 then 1 else 0) = 0 := by
      by_cases h1 : a = N - 1
      · rw [if_pos h1, if_neg (fun h2 => hab ⟨h1, h2⟩)]; grind
      · rw [if_neg h1]; grind
    grind


/-! ## Polynomials over ℚ as a commutative ring (for the CRT) -/

theorem rsum_reverse (n : Nat) (f : Nat → Rat) : rsum n (fun k => f (n - 1 - k)) = rsum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [rsum_succ, rsum_succ_front]
    have h1 : rsum n (fun k => f (n + 1 - 1 - k)) = rsum n (fun i => f (i + 1)) := by
      rw [← ih (fun i => f (i + 1))]
      exact rsum_congr _ _ _ (fun k hk => by congr 1; omega)
    rw [h1]; simp only [Nat.add_sub_cancel, Nat.sub_self]; grind

/-- Σ_{i<n} [j ≤ i]·G(i) = Σ_{l < n − j} G(j + l). -/
theorem rsum_from (n j : Nat) (G : Nat → Rat) :
    rsum n (fun i => if j ≤ i then G i else 0) = rsum (n - j) (fun l => G (j + l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rsum_succ, ih]
    by_cases h : j ≤ n
    · rw [if_pos h, show n + 1 - j = (n - j) + 1 by omega, rsum_succ, show j + (n - j) = n by omega]
    · rw [if_neg h, show n + 1 - j = 0 by omega, show n - j = 0 by omega]; simp only [rsum_zero]; grind

/-- A polynomial (or formal power series) over ℚ as its coefficient sequence; product = Cauchy product. -/
@[ext] structure RPoly where
  c : Nat → Rat

namespace RPoly

instance : Add RPoly := ⟨fun f g => ⟨fun k => f.c k + g.c k⟩⟩
instance : Neg RPoly := ⟨fun f => ⟨fun k => - f.c k⟩⟩
instance : Sub RPoly := ⟨fun f g => ⟨fun k => f.c k - g.c k⟩⟩
instance : Mul RPoly := ⟨fun f g => ⟨fun k => rsum (k + 1) (fun i => f.c i * g.c (k - i))⟩⟩
instance (n : Nat) : OfNat RPoly n := ⟨⟨fun k => if k = 0 then (n : Rat) else 0⟩⟩
instance : NatCast RPoly := ⟨fun n => ⟨fun k => if k = 0 then (n : Rat) else 0⟩⟩
instance : IntCast RPoly := ⟨fun n => ⟨fun k => if k = 0 then (n : Rat) else 0⟩⟩
instance : SMul Nat RPoly := ⟨fun n f => ⟨fun k => (n : Rat) * f.c k⟩⟩
instance : SMul Int RPoly := ⟨fun n f => ⟨fun k => (n : Rat) * f.c k⟩⟩

def npow : Nat → RPoly → RPoly
  | 0, _ => 1
  | n + 1, f => npow n f * f
instance : HPow RPoly Nat RPoly := ⟨fun f n => npow n f⟩

@[simp] theorem add_c (f g : RPoly) (k : Nat) : (f + g).c k = f.c k + g.c k := rfl
@[simp] theorem neg_c (f : RPoly) (k : Nat) : (-f).c k = - f.c k := rfl
@[simp] theorem sub_c (f g : RPoly) (k : Nat) : (f - g).c k = f.c k - g.c k := rfl
theorem mul_c (f g : RPoly) (k : Nat) : (f * g).c k = rsum (k + 1) (fun i => f.c i * g.c (k - i)) := rfl
@[simp] theorem ofNat_c (n k : Nat) : (no_index (OfNat.ofNat n : RPoly)).c k = if k = 0 then (n : Rat) else 0 := rfl
@[simp] theorem zero_c (k : Nat) : (0 : RPoly).c k = 0 := by show (if k = 0 then ((0 : Nat) : Rat) else 0) = 0; split <;> rfl
@[simp] theorem one_c (k : Nat) : (1 : RPoly).c k = if k = 0 then 1 else 0 := rfl

theorem mul_comm' (f g : RPoly) : f * g = g * f := by
  ext k; rw [mul_c, mul_c, ← rsum_reverse]
  apply rsum_congr; intro i hi; rw [show k - (k + 1 - 1 - i) = i by omega, show k + 1 - 1 - i = k - i by omega]
  grind

theorem rsum_prefix (n i : Nat) (F : Nat → Rat) (hi : i < n) :
    rsum n (fun j => if j ≤ i then F j else 0) = rsum (i + 1) F := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst h; rw [rsum_succ, if_pos (Nat.le_refl _), rsum_succ]
      congr 1; apply rsum_congr; intro j hj; rw [if_pos (by omega)]
    · rw [rsum_succ, ih (by omega), if_neg (by omega)]; grind

theorem mul_assoc' (f g h : RPoly) : f * g * h = f * (g * h) := by
  ext k
  simp only [mul_c]
  have lhs : rsum (k + 1) (fun i => rsum (i + 1) (fun j => f.c j * g.c (i - j)) * h.c (k - i)) =
      rsum (k + 1) (fun i => rsum (k + 1) (fun j => if j ≤ i then f.c j * g.c (i - j) * h.c (k - i) else 0)) := by
    apply rsum_congr; intro i hi
    rw [← rsum_mul_right, ← rsum_prefix (k + 1) i _ hi]
    try (apply rsum_congr; intro j _; split <;> grind)
  rw [lhs, rsum_swap]
  apply rsum_congr; intro j hj
  rw [rsum_congr (k + 1) _ (fun i => if j ≤ i then f.c j * g.c (i - j) * h.c (k - i) else 0) (fun i _ => rfl),
    rsum_from, ← rsum_mul_left, show k - j + 1 = k + 1 - j by omega]
  apply rsum_congr; intro l _
  rw [show j + l - j = l by omega, show k - (j + l) = k - j - l by omega]; grind

theorem mul_add' (f g h : RPoly) : f * (g + h) = f * g + f * h := by
  ext k; simp only [mul_c, add_c]; rw [← rsum_add]; apply rsum_congr; intro i _; grind

theorem mul_one' (f : RPoly) : f * 1 = f := by
  ext k; rw [mul_c, rsum_single (k + 1) k _ (by omega) (fun i hi hik => by simp [show k - i ≠ 0 by omega])]
  simp

theorem zero_mul' (f : RPoly) : 0 * f = 0 := by
  ext k; rw [mul_c, rsum_eq_zero _ _ (fun i _ => by simp)]; simp

theorem natCast_mul' (n : Nat) (f : RPoly) : (n : RPoly) * f = ⟨fun k => (n : Rat) * f.c k⟩ := by
  ext k; rw [mul_c, rsum_single (k + 1) 0 _ (by omega) (fun i _ hi => by
    show (if i = 0 then (n : Rat) else 0) * f.c (k - i) = 0; rw [if_neg hi]; grind)]
  show (if 0 = 0 then (n : Rat) else 0) * f.c (k - 0) = (n : Rat) * f.c k
  simp

instance : Lean.Grind.CommRing RPoly where
  add_zero f := by ext k; simp; grind
  add_comm f g := by ext k; simp; grind
  add_assoc f g h := by ext k; simp; grind
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul f := by rw [mul_comm', mul_one']
  left_distrib := mul_add'
  right_distrib f g h := by rw [mul_comm', mul_add', mul_comm' h, mul_comm' h]
  zero_mul := zero_mul'
  mul_zero f := by rw [mul_comm', zero_mul']
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by ext k; simp; split <;> grind
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul n f := by rw [natCast_mul']; rfl
  neg_add_cancel f := by ext k; simp; grind
  sub_eq_add_neg f g := by ext k; simp; grind
  neg_zsmul i f := by ext k; show ((-i : Int) : Rat) * f.c k = - ((i : Rat) * f.c k); grind
  zsmul_natCast_eq_nsmul n f := by ext k; show ((n : Int) : Rat) * f.c k = (n : Rat) * f.c k; rw [Rat.intCast_natCast]
  intCast_ofNat n := by ext k; show (if k = 0 then ((n : Int) : Rat) else 0) = (if k = 0 then (n : Rat) else 0); rw [Rat.intCast_natCast]
  intCast_neg i := by
    ext k; show (if k = 0 then ((-i : Int) : Rat) else 0) = - (if k = 0 then (i : Rat) else 0); split <;> grind
  mul_comm := mul_comm'

example (a b c : RPoly) : (a + b) * (a - b) * c = a * a * c - b * b * c := by grind

end RPoly

namespace RPoly

/-! ### Degree bounds, congruences and the polynomial CRT (Theorem 8.3.2) -/

/-- deg f < d. -/
def Bounded (f : RPoly) (d : Nat) : Prop := ∀ k, d ≤ k → f.c k = 0
/-- f is a polynomial (finitely many nonzero coefficients). -/
def IsPoly (f : RPoly) : Prop := ∃ d, f.Bounded d
/-- f ≡ g (mod m) with a polynomial quotient: f − g = q·m. -/
def Cong (m f g : RPoly) : Prop := ∃ q, q.IsPoly ∧ f - g = q * m
/-- m is monic of degree d. -/
def Monic (m : RPoly) (d : Nat) : Prop := m.c d = 1 ∧ m.Bounded (d + 1)

/-- The constant polynomial c. -/
def const (c : Rat) : RPoly := ⟨fun k => if k = 0 then c else 0⟩
/-- The indeterminate p. -/
def X : RPoly := ⟨fun k => if k = 1 then 1 else 0⟩

theorem bounded_mono {f : RPoly} {a b : Nat} (h : f.Bounded a) (hab : a ≤ b) : f.Bounded b :=
  fun k hk => h k (by omega)

theorem bounded_add {f g : RPoly} {a b : Nat} (hf : f.Bounded a) (hg : g.Bounded b) : (f + g).Bounded (max a b) := by
  intro k hk; simp only [add_c, hf k (by omega), hg k (by omega)]; grind

theorem bounded_sub {f g : RPoly} {a b : Nat} (hf : f.Bounded a) (hg : g.Bounded b) : (f - g).Bounded (max a b) := by
  intro k hk; simp only [sub_c, hf k (by omega), hg k (by omega)]; grind

theorem bounded_mul {f g : RPoly} {a b : Nat} (hf : f.Bounded a) (hg : g.Bounded b) : (f * g).Bounded (a + b) := by
  intro k hk; rw [mul_c]; apply rsum_eq_zero; intro i _
  by_cases hi : a ≤ i
  · rw [hf i hi]; grind
  · rw [hg (k - i) (by omega)]; grind

/-- deg(h·x) ≤ N + L − 2: the product of an N-term and an L-term polynomial has N + L − 1 coefficients. -/
theorem bounded_mul' {f g : RPoly} {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : f.Bounded a) (hg : g.Bounded b) :
    (f * g).Bounded (a + b - 1) := by
  intro k hk; rw [mul_c]; apply rsum_eq_zero; intro i _
  by_cases hi : a ≤ i
  · rw [hf i hi]; grind
  · rw [hg (k - i) (by omega)]; grind

/-- The top coefficient of h·x is h_{N−1}·x_{L−1}. -/
theorem top_coef_mul {f g : RPoly} {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : f.Bounded a) (hg : g.Bounded b) :
    (f * g).c (a + b - 2) = f.c (a - 1) * g.c (b - 1) := by
  rw [mul_c, rsum_single _ (a - 1) _ (by omega) (fun i _ hi => by
    by_cases h : a ≤ i
    · rw [hf i h]; grind
    · rw [hg _ (by omega)]; grind)]
  rw [show a + b - 2 - (a - 1) = b - 1 by omega]

theorem isPoly_add {f g : RPoly} (hf : f.IsPoly) (hg : g.IsPoly) : (f + g).IsPoly :=
  let ⟨_, ha⟩ := hf; let ⟨_, hb⟩ := hg; ⟨_, bounded_add ha hb⟩
theorem isPoly_sub {f g : RPoly} (hf : f.IsPoly) (hg : g.IsPoly) : (f - g).IsPoly :=
  let ⟨_, ha⟩ := hf; let ⟨_, hb⟩ := hg; ⟨_, bounded_sub ha hb⟩
theorem isPoly_mul {f g : RPoly} (hf : f.IsPoly) (hg : g.IsPoly) : (f * g).IsPoly :=
  let ⟨_, ha⟩ := hf; let ⟨_, hb⟩ := hg; ⟨_, bounded_mul ha hb⟩
theorem isPoly_const (c : Rat) : (const c).IsPoly := ⟨1, fun k hk => by simp [const]; omega⟩
theorem isPoly_ofNat (n : Nat) : (OfNat.ofNat n : RPoly).IsPoly := ⟨1, fun k hk => by simp; omega⟩
theorem isPoly_zero : (0 : RPoly).IsPoly := isPoly_ofNat 0
theorem isPoly_one : (1 : RPoly).IsPoly := isPoly_ofNat 1
theorem isPoly_neg {f : RPoly} (hf : f.IsPoly) : (-f).IsPoly := by
  have : -f = 0 - f := by grind
  rw [this]; exact isPoly_sub isPoly_zero hf
theorem isPoly_X : X.IsPoly := ⟨2, fun k hk => by simp [X]; omega⟩

theorem cong_refl (m f : RPoly) : Cong m f f := ⟨0, isPoly_zero, by grind⟩
theorem cong_symm {m f g : RPoly} (h : Cong m f g) : Cong m g f := by
  obtain ⟨q, hq, e⟩ := h; exact ⟨-q, isPoly_neg hq, by grind⟩
theorem cong_trans {m f g h : RPoly} (h1 : Cong m f g) (h2 : Cong m g h) : Cong m f h := by
  obtain ⟨q1, hq1, e1⟩ := h1; obtain ⟨q2, hq2, e2⟩ := h2; exact ⟨q1 + q2, isPoly_add hq1 hq2, by grind⟩
theorem cong_add {m a b c d : RPoly} (h1 : Cong m a b) (h2 : Cong m c d) : Cong m (a + c) (b + d) := by
  obtain ⟨q1, hq1, e1⟩ := h1; obtain ⟨q2, hq2, e2⟩ := h2; exact ⟨q1 + q2, isPoly_add hq1 hq2, by grind⟩
theorem cong_mul_right {m a b : RPoly} (h : Cong m a b) (c : RPoly) (hc : c.IsPoly) : Cong m (a * c) (b * c) := by
  obtain ⟨q, hq, e⟩ := h; exact ⟨q * c, isPoly_mul hq hc, by grind⟩
/-- Congruences multiply: h ≡ h′, x ≡ x′ ⇒ h·x ≡ h′·x′. -/
theorem cong_mul {m a b c d : RPoly} (h1 : Cong m a b) (h2 : Cong m c d) (ha : a.IsPoly) (hd : d.IsPoly) :
    Cong m (a * c) (b * d) := by
  obtain ⟨q1, hq1, e1⟩ := h1; obtain ⟨q2, hq2, e2⟩ := h2
  exact ⟨a * q2 + q1 * d, isPoly_add (isPoly_mul ha hq2) (isPoly_mul hq1 hd), by grind⟩
theorem cong_zero_of_mul (m q : RPoly) (hq : q.IsPoly) : Cong m (q * m) 0 := ⟨q, hq, by grind⟩
theorem cong_of_dvd {m m' f g : RPoly} (h : Cong m' f g) (r : RPoly) (hr : r.IsPoly) (hm : m' = r * m) : Cong m f g := by
  obtain ⟨q, hq, e⟩ := h; exact ⟨q * r, isPoly_mul hq hr, by rw [e, hm]; grind⟩

/-- A nonzero polynomial has a top nonzero coefficient. -/
theorem exists_top (q : RPoly) : ∀ E, q.Bounded E → (∃ k, q.c k ≠ 0) → ∃ e, q.c e ≠ 0 ∧ ∀ k, e < k → q.c k = 0
  | 0, hb, ⟨k, hk⟩ => absurd (hb k (Nat.zero_le _)) hk
  | E + 1, hb, hex => by
    by_cases h : q.c E = 0
    · exact exists_top q E (fun k hk => by
        by_cases e : k = E
        · rw [e]; exact h
        · exact hb k (by omega)) hex
    · exact ⟨E, h, fun k hk => hb k (by omega)⟩

/-- A multiple q·m of a monic m of degree d with deg < d is zero (division is unique). -/
theorem eq_zero_of_mul_monic {m q : RPoly} {d : Nat} (hm : m.Monic d) (hq : q.IsPoly) (hb : (q * m).Bounded d) :
    q * m = 0 := by
  by_cases hz : ∃ k, q.c k ≠ 0
  · obtain ⟨E, hE⟩ := hq
    obtain ⟨e, he, htop⟩ := exists_top q E hE hz
    exfalso; apply he
    have h1 := hb (e + d) (by omega)
    rw [mul_c, rsum_single _ e _ (by omega) (fun i _ hi => by
      by_cases h : e < i
      · rw [htop i h]; grind
      · rw [hm.2 _ (by omega)]; grind)] at h1
    rw [show e + d - e = d by omega, hm.1] at h1; grind
  · have : q = 0 := by ext k; simp only [zero_c]; exact Classical.byContradiction (fun h => hz ⟨k, h⟩)
    rw [this]; grind

/-- **Uniqueness of the residue**: two polynomials of degree < deg m congruent modulo a monic m are equal. -/
theorem cong_unique {m f g : RPoly} {d : Nat} (hm : m.Monic d) (hf : f.Bounded d) (hg : g.Bounded d)
    (h : Cong m f g) : f = g := by
  obtain ⟨q, hq, e⟩ := h
  have hb : (q * m).Bounded d := by rw [← e]; have := bounded_sub hf hg; simpa using this
  have := eq_zero_of_mul_monic hm hq hb
  rw [this] at e; grind

/-- Σ_{i<K} Fᵢ and Π_{i<K} Fᵢ of polynomials. -/
def psum : Nat → (Nat → RPoly) → RPoly
  | 0, _ => 0
  | K + 1, F => psum K F + F K
def pprod : Nat → (Nat → RPoly) → RPoly
  | 0, _ => 1
  | K + 1, F => pprod K F * F K

theorem isPoly_psum (K : Nat) (F : Nat → RPoly) (h : ∀ i, i < K → (F i).IsPoly) : (psum K F).IsPoly := by
  induction K with
  | zero => exact isPoly_zero
  | succ K ih => exact isPoly_add (ih (fun i hi => h i (by omega))) (h K (by omega))

theorem isPoly_pprod (K : Nat) (F : Nat → RPoly) (h : ∀ i, i < K → (F i).IsPoly) : (pprod K F).IsPoly := by
  induction K with
  | zero => exact isPoly_one
  | succ K ih => exact isPoly_mul (ih (fun i hi => h i (by omega))) (h K (by omega))

theorem cong_psum_zero (m : RPoly) (K : Nat) (F : Nat → RPoly) (h : ∀ i, i < K → Cong m (F i) 0) :
    Cong m (psum K F) 0 := by
  induction K with
  | zero => exact cong_refl m 0
  | succ K ih =>
    have := cong_add (ih (fun i hi => h i (by omega))) (h K (by omega))
    simp only [psum]; rw [show (0 : RPoly) = 0 + 0 by grind]; exact this

theorem psum_mul (K : Nat) (F : Nat → RPoly) (c : RPoly) : psum K F * c = psum K (fun i => F i * c) := by
  induction K with
  | zero => simp only [psum]; grind
  | succ K ih => simp only [psum]; rw [← ih]; grind

theorem psum_sub (K : Nat) (F G : Nat → RPoly) : psum K F - psum K G = psum K (fun i => F i - G i) := by
  induction K with
  | zero => simp only [psum]; grind
  | succ K ih => simp only [psum]; rw [← ih]; grind

/-- Mᵢ(p) = Π_{l≠i} m⁽ˡ⁾(p) = m(p)/m⁽ⁱ⁾(p). -/
def Mexcept (K : Nat) (mi : Nat → RPoly) (i : Nat) : RPoly := pprod K (fun l => if l = i then 1 else mi l)

theorem isPoly_Mexcept (K : Nat) (mi : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly) (i : Nat) :
    (Mexcept K mi i).IsPoly :=
  isPoly_pprod K _ (fun l hl => by split; exact isPoly_one; exact hp l hl)

/-- m⁽ⁱ⁾·Mᵢ = m. -/
theorem mi_mul_Mexcept (K : Nat) (mi : Nat → RPoly) (i : Nat) (hi : i < K) :
    mi i * Mexcept K mi i = pprod K mi := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [Mexcept, pprod] at ih ⊢
    by_cases h : K = i
    · subst h
      rw [if_pos rfl]
      have : pprod K (fun l => if l = K then 1 else mi l) = pprod K mi := by
        clear ih hi
        have : ∀ K', K' ≤ K → pprod K' (fun l => if l = K then 1 else mi l) = pprod K' mi := by
          intro K' hK'
          induction K' with
          | zero => rfl
          | succ K' ih' => simp only [pprod]; rw [ih' (by omega), if_neg (by omega)]
        exact this K (Nat.le_refl _)
      rw [this]; grind
    · rw [if_neg h, ← ih (by omega)]; grind

/-- m⁽ʲ⁾ divides Mᵢ for j ≠ i. -/
theorem Mexcept_dvd (K : Nat) (mi : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly) (i j : Nat) (hj : j < K)
    (hij : j ≠ i) : ∃ R, R.IsPoly ∧ Mexcept K mi i = mi j * R := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [Mexcept, pprod] at ih ⊢
    by_cases h : K = j
    · subst h
      refine ⟨pprod K (fun l => if l = i then 1 else mi l), isPoly_pprod K _ (fun l hl => by
        split; exact isPoly_one; exact hp l (by omega)), ?_⟩
      rw [if_neg (fun e => hij e)]; grind
    · obtain ⟨R, hR, e⟩ := ih (fun l hl => hp l (by omega)) (by omega)
      refine ⟨R * (if K = i then 1 else mi K), isPoly_mul hR (by split; exact isPoly_one; exact hp K (by omega)), ?_⟩
      rw [e]; grind

/-- The CRT idempotents sum to 1 modulo m: Σᵢ NᵢMᵢ ≡ 1 (mod m), from the Bézout identities (8.37). -/
theorem crt_idem (K : Nat) (mi Ni ni : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly)
    (hN : ∀ i, i < K → (Ni i).IsPoly) (hn : ∀ i, i < K → (ni i).IsPoly)
    (hbez : ∀ i, i < K → Ni i * Mexcept K mi i + ni i * mi i = 1) :
    Cong (pprod K mi) (psum K (fun i => Ni i * Mexcept K mi i)) 1 := by
  let m := pprod K mi
  let e := fun i => Ni i * Mexcept K mi i
  have hpe : ∀ i, i < K → (e i).IsPoly := fun i hi => isPoly_mul (hN i hi) (isPoly_Mexcept K mi hp i)
  -- eᵢ·eⱼ ≡ 0 (mod m) for i ≠ j
  have hee : ∀ i j, i < K → j < K → i ≠ j → Cong m (e i * e j) 0 := by
    intro i j hi hj hij
    obtain ⟨R, hR, hRe⟩ := Mexcept_dvd K mi hp i j hj (fun h => hij h.symm)
    have hm := mi_mul_Mexcept K mi j hj
    refine ⟨Ni i * Ni j * R, isPoly_mul (isPoly_mul (hN i hi) (hN j hj)) hR, ?_⟩
    simp only [e, m]; rw [hRe, ← hm]; grind
  -- Π_{j<k}(1 − eⱼ) ≡ 1 − Σ_{j<k} eⱼ
  have hP : ∀ k, k ≤ K → Cong m (pprod k (fun j => 1 - e j)) (1 - psum k e) := by
    intro k hk
    induction k with
    | zero => simp only [pprod, psum]; exact ⟨0, isPoly_zero, by grind⟩
    | succ k ih =>
      have h1 := cong_mul_right (ih (by omega)) (1 - e k) (isPoly_sub isPoly_one (hpe k (by omega)))
      have h2 : Cong m (psum k e * e k) 0 := by
        rw [psum_mul]; exact cong_psum_zero m k _ (fun j hj => hee j k (by omega) (by omega) (by omega))
      obtain ⟨q1, hq1, e1⟩ := h1; obtain ⟨q2, hq2, e2⟩ := h2
      refine ⟨q1 + q2, isPoly_add hq1 hq2, ?_⟩
      simp only [pprod, psum] at e1 e2 ⊢; grind
  -- Π_j (1 − eⱼ) = Π_j nⱼmⱼ ≡ 0
  have hz : pprod K (fun j => 1 - e j) = pprod K ni * m := by
    simp only [m]
    have : ∀ k, k ≤ K → pprod k (fun j => 1 - e j) = pprod k ni * pprod k mi := by
      intro k hk
      induction k with
      | zero => simp only [pprod]; grind
      | succ k ih =>
        simp only [pprod]; rw [ih (by omega)]
        have := hbez k (by omega); simp only [e]
        rw [show 1 - Ni k * Mexcept K mi k = ni k * mi k by grind]; grind
    exact this K (Nat.le_refl _)
  have h0 := hP K (Nat.le_refl _)
  rw [hz] at h0
  obtain ⟨q, hq, eq⟩ := h0
  exact ⟨q - pprod K ni, isPoly_sub hq (isPoly_pprod K ni hn), by grind⟩

/-- **CRT for polynomials (Theorem 8.3.2, eq. 8.36/8.42).** With m = Π m⁽ⁱ⁾, Mᵢ = m/m⁽ⁱ⁾ and the Bézout
    coefficients Nᵢ (8.37): if s ≡ sᵢ (mod m⁽ⁱ⁾) for every i, then s ≡ Σᵢ sᵢ·Nᵢ·Mᵢ (mod m). -/
theorem crt_poly (K : Nat) (mi Ni ni : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly)
    (hN : ∀ i, i < K → (Ni i).IsPoly) (hn : ∀ i, i < K → (ni i).IsPoly)
    (hbez : ∀ i, i < K → Ni i * Mexcept K mi i + ni i * mi i = 1)
    (s : RPoly) (hs : s.IsPoly) (si : Nat → RPoly) (hsi : ∀ i, i < K → Cong (mi i) s (si i)) :
    Cong (pprod K mi) s (psum K (fun i => si i * Ni i * Mexcept K mi i)) := by
  obtain ⟨q, hq, e⟩ := crt_idem K mi Ni ni hp hN hn hbez
  -- s − Σ sᵢNᵢMᵢ = s·(1 − Σ NᵢMᵢ) + Σ (s − sᵢ)NᵢMᵢ, each part a multiple of m
  have h2 : Cong (pprod K mi) (psum K (fun i => (s - si i) * Ni i * Mexcept K mi i)) 0 := by
    apply cong_psum_zero; intro i hi
    obtain ⟨qi, hqi, ei⟩ := hsi i hi
    refine ⟨qi * Ni i, isPoly_mul hqi (hN i hi), ?_⟩
    rw [ei, ← mi_mul_Mexcept K mi i hi]; grind
  obtain ⟨q2, hq2, e2⟩ := h2
  refine ⟨q2 - s * q, isPoly_sub hq2 (isPoly_mul hs hq), ?_⟩
  have hsplit : psum K (fun i => (s - si i) * Ni i * Mexcept K mi i) =
      s * psum K (fun i => Ni i * Mexcept K mi i) - psum K (fun i => si i * Ni i * Mexcept K mi i) := by
    rw [show s * psum K (fun i => Ni i * Mexcept K mi i) = psum K (fun i => Ni i * Mexcept K mi i) * s by grind,
      psum_mul, psum_sub]
    congr 1; funext i; grind
  rw [hsplit] at e2
  grind

/-! ### The Winograd algorithm (Algorithm 8.3.1) and its modified form (Algorithm 8.3.2) -/

/-- **Winograd algorithm is correct.** h has N coefficients, x has L; m = Π m⁽ⁱ⁾ is monic of degree d ≥ N + L − 1
    (deg m > deg s); Nᵢ, nᵢ satisfy (8.37). If hᵢ ≡ h, xᵢ ≡ x (mod m⁽ⁱ⁾) (8.44), sᵢ ≡ hᵢxᵢ (mod m⁽ⁱ⁾) (8.45), and
    r has degree < d with r ≡ Σᵢ sᵢNᵢMᵢ (mod m) (8.42), then r = h·x. -/
theorem winograd_correct (K : Nat) (mi Ni ni : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly)
    (hN : ∀ i, i < K → (Ni i).IsPoly) (hn : ∀ i, i < K → (ni i).IsPoly)
    (hbez : ∀ i, i < K → Ni i * Mexcept K mi i + ni i * mi i = 1) (d : Nat) (hm : (pprod K mi).Monic d)
    (h x : RPoly) (N L : Nat) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hh : h.Bounded N) (hx : x.Bounded L) (hd : N + L - 1 ≤ d)
    (hi xi si : Nat → RPoly) (hhi : ∀ i, i < K → Cong (mi i) h (hi i)) (hxi : ∀ i, i < K → Cong (mi i) x (xi i))
    (hpi : ∀ i, i < K → (xi i).IsPoly) (hsi : ∀ i, i < K → Cong (mi i) (si i) (hi i * xi i))
    (r : RPoly) (hr : r.Bounded d) (hrc : Cong (pprod K mi) r (psum K (fun i => si i * Ni i * Mexcept K mi i))) :
    r = h * x := by
  have hs : ∀ i, i < K → Cong (mi i) (h * x) (si i) := fun i hi =>
    cong_trans (cong_mul (hhi i hi) (hxi i hi) ⟨N, hh⟩ (hpi i hi)) (cong_symm (hsi i hi))
  have hc := crt_poly K mi Ni ni hp hN hn hbez (h * x) (isPoly_mul ⟨N, hh⟩ ⟨L, hx⟩) si hs
  exact cong_unique hm hr (bounded_mono (bounded_mul' hN1 hL1 hh hx) hd) (cong_trans hrc (cong_symm hc))

/-- **Modified Winograd algorithm is correct.** Now deg m = d = N + L − 2 = deg s; apply the CRT to
    s′ = s − h_{N−1}x_{L−1}·m (same residues), and s = r + h_{N−1}x_{L−1}·m. -/
theorem modWinograd_correct (K : Nat) (mi Ni ni : Nat → RPoly) (hp : ∀ i, i < K → (mi i).IsPoly)
    (hN : ∀ i, i < K → (Ni i).IsPoly) (hn : ∀ i, i < K → (ni i).IsPoly)
    (hbez : ∀ i, i < K → Ni i * Mexcept K mi i + ni i * mi i = 1) (N L : Nat) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L)
    (hm : (pprod K mi).Monic (N + L - 2))
    (h x : RPoly) (hh : h.Bounded N) (hx : x.Bounded L)
    (hi xi si : Nat → RPoly) (hhi : ∀ i, i < K → Cong (mi i) h (hi i)) (hxi : ∀ i, i < K → Cong (mi i) x (xi i))
    (hpi : ∀ i, i < K → (xi i).IsPoly) (hsi : ∀ i, i < K → Cong (mi i) (si i) (hi i * xi i))
    (r : RPoly) (hr : r.Bounded (N + L - 2))
    (hrc : Cong (pprod K mi) r (psum K (fun i => si i * Ni i * Mexcept K mi i))) :
    h * x = r + const (h.c (N - 1) * x.c (L - 1)) * pprod K mi := by
  let c := const (h.c (N - 1) * x.c (L - 1))
  let s' := h * x - c * pprod K mi
  have hs : ∀ i, i < K → Cong (mi i) (h * x) (si i) := fun i hi =>
    cong_trans (cong_mul (hhi i hi) (hxi i hi) ⟨N, hh⟩ (hpi i hi)) (cong_symm (hsi i hi))
  have hc := crt_poly K mi Ni ni hp hN hn hbez (h * x) (isPoly_mul ⟨N, hh⟩ ⟨L, hx⟩) si hs
  have hs' : Cong (pprod K mi) s' (h * x) := ⟨-c, isPoly_neg (isPoly_const _), by simp only [s']; grind⟩
  have hb : s'.Bounded (N + L - 2) := by
    intro k hk
    simp only [s', sub_c]
    have hmul : (c * pprod K mi).c k = h.c (N - 1) * x.c (L - 1) * (pprod K mi).c k := by
      rw [mul_c, rsum_single _ 0 _ (by omega) (fun i _ hi => by simp [c, const, hi])]; simp [c, const]
    rw [hmul]
    by_cases e : k = N + L - 2
    · subst e; rw [top_coef_mul hN1 hL1 hh hx, hm.1]; grind
    · rw [bounded_mul' hN1 hL1 hh hx k (by omega), hm.2 k (by omega)]; grind
  have := cong_unique hm hr hb (cong_trans hrc (cong_symm (cong_trans hs' hc)))
  simp only [s'] at this; rw [this]; grind

end RPoly

/-! ## Iterated convolution (§8.4, Algorithm 8.4.1) -/

/-- Nesting: the outer algorithm F₁ works on blocks of b coefficients (h(p) = Σᵤ hᵤ(p)·qᵘ, q = pᵇ, (8.62)); every
    block product is computed by the inner b × b algorithm F₂; output blocks overlap by b − 1 (8.63). -/
def FC.nest (F1 F2 : FC) (b : Nat) : FC where
  N := F1.N * b
  L := F1.L * b
  n := (F1.n - 1) * b + F2.n
  m := F1.m * F2.m
  A i a := F1.A (i / F2.m) (a / b) * F2.A (i % F2.m) (a % b)
  D i c := F1.D (i / F2.m) (c / b) * F2.D (i % F2.m) (c % b)
  C k i := rsum F1.n (fun w => rsum F2.n (fun r => if w * b + r = k then F1.C w (i / F2.m) * F2.C r (i % F2.m) else 0))

theorem rsum_mul_split (m1 m2 : Nat) (f : Nat → Rat) :
    rsum (m1 * m2) f = rsum m1 (fun i1 => rsum m2 (fun i2 => f (i1 * m2 + i2))) := by
  induction m1 with
  | zero => simp
  | succ m1 ih =>
    rw [Nat.succ_mul, rsum_succ, ← ih]
    -- rsum (a + b) f = rsum a f + rsum b (f (a + ·))
    have : ∀ a c, rsum (a + c) f = rsum a f + rsum c (fun i => f (a + i)) := by
      intro a c; induction c with
      | zero => simp only [Nat.add_zero, rsum_zero]; grind
      | succ c ihc => rw [← Nat.add_assoc, rsum_succ, ihc, rsum_succ]; grind
    rw [this]

/-- **Iterated convolution is correct**: nesting a valid N₁ × L₁ algorithm with a valid b × b algorithm gives a
    valid N₁b × L₁b algorithm with M₁·M₂ multiplications. -/
theorem nest_valid (F1 F2 : FC) (b : Nat) (hb : 1 ≤ b) (hN1 : 1 ≤ F1.N) (hL1 : 1 ≤ F1.L)
    (h1 : F1.LinValid) (h2 : F2.LinValid) (hN2 : F2.N = b) (hL2 : F2.L = b) : (F1.nest F2 b).LinValid := by
  obtain ⟨hn1, hv1⟩ := h1; obtain ⟨hn2, hv2⟩ := h2
  have hn : (F1.nest F2 b).n = (F1.nest F2 b).N + (F1.nest F2 b).L - 1 := by
    simp only [FC.nest]; rw [hn1, hn2, hN2, hL2]
    obtain ⟨N', hN'⟩ : ∃ N', F1.N = N' + 1 := ⟨F1.N - 1, by omega⟩
    obtain ⟨L', hL'⟩ : ∃ L', F1.L = L' + 1 := ⟨F1.L - 1, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hN', hL', hb', show N' + 1 + (L' + 1) - 1 - 1 = N' + L' by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  refine ⟨hn, ?_⟩
  intro k hk a ha c hc
  simp only [FC.nest] at hk ha hc
  have hm2 : ∀ i2, i2 < F2.m → ∀ i1, (i1 * F2.m + i2) / F2.m = i1 ∧ (i1 * F2.m + i2) % F2.m = i2 := by
    intro i2 hi2 i1
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi2, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
  have hua : a / b < F1.N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
  have hvc : c / b < F1.L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
  have hra : a % b < F2.N := hN2 ▸ Nat.mod_lt _ (by omega)
  have hrc : c % b < F2.L := hL2 ▸ Nat.mod_lt _ (by omega)
  simp only [FC.tensor, FC.nest]
  rw [rsum_mul_split]
  -- regroup into Σ_w Σ_r [wb + r = k]·T₁(w)·T₂(r)
  have e1 : rsum F1.m (fun i1 => rsum F2.m (fun i2 =>
        rsum F1.n (fun w => rsum F2.n (fun r => if w * b + r = k then
          F1.C w ((i1 * F2.m + i2) / F2.m) * F2.C r ((i1 * F2.m + i2) % F2.m) else 0)) *
        (F1.A ((i1 * F2.m + i2) / F2.m) (a / b) * F2.A ((i1 * F2.m + i2) % F2.m) (a % b)) *
        (F1.D ((i1 * F2.m + i2) / F2.m) (c / b) * F2.D ((i1 * F2.m + i2) % F2.m) (c % b)))) =
      rsum F1.m (fun i1 => rsum F2.m (fun i2 => rsum F1.n (fun w => rsum F2.n (fun r =>
        if w * b + r = k then (F1.C w i1 * F1.A i1 (a / b) * F1.D i1 (c / b)) *
          (F2.C r i2 * F2.A i2 (a % b) * F2.D i2 (c % b)) else 0)))) := by
    apply rsum_congr; intro i1 _; apply rsum_congr; intro i2 hi2
    obtain ⟨d1, d2⟩ := hm2 i2 hi2 i1
    rw [d1, d2, ← rsum_mul_right, ← rsum_mul_right]
    apply rsum_congr; intro w _; rw [← rsum_mul_right, ← rsum_mul_right]
    apply rsum_congr; intro r _; split <;> grind
  rw [e1]
  -- move the w, r sums outside
  rw [rsum_congr _ _ (fun i1 => rsum F1.n (fun w => rsum F2.m (fun i2 => rsum F2.n (fun r =>
        if w * b + r = k then (F1.C w i1 * F1.A i1 (a / b) * F1.D i1 (c / b)) *
          (F2.C r i2 * F2.A i2 (a % b) * F2.D i2 (c % b)) else 0))))
      (fun i1 _ => rsum_swap _ _ _), rsum_swap]
  rw [rsum_congr _ _ (fun w => rsum F2.m (fun i2 => rsum F1.m (fun i1 => rsum F2.n (fun r =>
        if w * b + r = k then (F1.C w i1 * F1.A i1 (a / b) * F1.D i1 (c / b)) *
          (F2.C r i2 * F2.A i2 (a % b) * F2.D i2 (c % b)) else 0))))
      (fun w _ => rsum_swap _ _ _)]
  rw [rsum_congr _ _ (fun w => rsum F2.n (fun r => if w * b + r = k then
        F1.tensor w (a / b) (c / b) * F2.tensor r (a % b) (c % b) else 0)) (fun w _ => by
    rw [rsum_congr _ _ (fun i2 => rsum F2.n (fun r => rsum F1.m (fun i1 =>
        if w * b + r = k then (F1.C w i1 * F1.A i1 (a / b) * F1.D i1 (c / b)) *
          (F2.C r i2 * F2.A i2 (a % b) * F2.D i2 (c % b)) else 0))) (fun i2 _ => rsum_swap _ _ _), rsum_swap]
    apply rsum_congr; intro r _
    split
    · simp only [FC.tensor]; rw [← rsum_mul_right, rsum_swap]
      apply rsum_congr; intro i1 _; rw [← rsum_mul_left]
    · exact rsum_eq_zero _ _ (fun _ _ => rsum_eq_zero _ _ (fun _ _ => rfl)))]
  -- use validity of both levels
  have hw : F1.n = F1.N + F1.L - 1 := hn1
  rw [rsum_single F1.n (a / b + c / b) _ (by omega) (fun w hw' hne => rsum_eq_zero _ _ (fun r hr => by
      split
      · rw [hv1 w hw' _ hua _ hvc]; simp only [linT]; rw [if_neg (fun e => hne e.symm)]; grind
      · rfl))]
  rw [rsum_single F2.n (a % b + c % b) _ (by omega) (fun r hr hne => by
      split
      · rw [hv2 r hr _ hra _ hrc]; simp only [linT]; rw [if_neg (fun e => hne e.symm)]; grind
      · rfl)]
  rw [hv1 _ (by omega) _ hua _ hvc, hv2 _ (by omega) _ hra _ hrc]
  simp only [linT, if_true]
  have ha' : a = a / b * b + a % b := (Nat.div_add_mod' a b).symm
  have hc' : c = c / b * b + c % b := (Nat.div_add_mod' c b).symm
  by_cases h : a + c = k
  · rw [if_pos (by rw [Nat.add_mul]; omega), if_pos h]; grind
  · rw [if_neg (by rw [Nat.add_mul]; omega), if_neg h]

/-! ## Book instances (all checked exactly by the kernel) -/

/-- A matrix from its rows. -/
def ofRows (l : List (List Rat)) : Nat → Nat → Rat := fun i j => (l.getD i []).getD j 0

/-- Coefficient of h_a x_b in s_k for the product mod p² + 1 (used by the complex multiplication (8.2)). -/
def negT (k a b : Nat) : Rat := if a + b = k then 1 else if a + b = k + 2 then -1 else 0

/-- (8.2): complex multiplication (a + jb)(c + jd) with 3 multiplications: h = (c, d), x = (a, b),
    H = (c − d, c + d, d), X = (a, b, a − b), (e, f) = (H₀X₀ + H₂X₂, H₁X₁ + H₂X₂). -/
def complexMul : FC := ⟨2, 2, 2, 3, ofRows [[1, -1], [1, 1], [0, 1]], ofRows [[1, 0], [0, 1], [1, -1]],
  ofRows [[1, 0, 1], [0, 1, 1]]⟩
theorem complexMul_valid : complexMul.Valid negT := complexMul.valid_of_check _ (by decide +kernel)

/-- Example 8.2.1 (8.11): 2 × 2 Cook–Toom, β = 0, 1, −1; H = (h₀, (h₀+h₁)/2, (h₀−h₁)/2). 3 mults. -/
def ex821 : FC := ⟨2, 2, 3, 3, ofRows [[1, 0], [1/2, 1/2], [1/2, -1/2]], ofRows [[1, 0], [1, 1], [1, -1]],
  ofRows [[1, 0, 0], [0, 1, -1], [-1, 1, 1]]⟩
theorem ex821_valid : ex821.LinValid := ⟨rfl, ex821.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.2.2 (8.16): 2 × 3 Cook–Toom, β = 0, 1, −1, 2; H = (h₀/2, (h₀+h₁)/2, (h₀−h₁)/6, (h₀+2h₁)/6). 4 mults. -/
def ex822 : FC := ⟨2, 3, 4, 4, ofRows [[1/2, 0], [1/2, 1/2], [1/6, -1/6], [1/6, 1/3]],
  ofRows [[1, 0, 0], [1, 1, 1], [1, -1, 1], [1, 2, 4]],
  ofRows [[2, 0, 0, 0], [-1, 2, -2, -1], [-2, 1, 3, 0], [1, -1, -1, 1]]⟩
theorem ex822_valid : ex822.LinValid := ⟨rfl, ex822.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.2.3 (8.28): 2 × 2 modified Cook–Toom, β = 0, −1. 3 mults, 3 adds. -/
def ex823 : FC := ⟨2, 2, 3, 3, ofRows [[1, 0], [1, -1], [0, 1]], ofRows [[1, 0], [1, -1], [0, 1]],
  ofRows [[1, 0, 0], [1, -1, 1], [0, 0, 1]]⟩
theorem ex823_valid : ex823.LinValid := ⟨rfl, ex823.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.2.4 (8.33): 2 × 3 modified Cook–Toom, β = 0, ±1. 4 mults, 7 adds. -/
def ex824 : FC := ⟨2, 3, 4, 4, ofRows [[1, 0], [1/2, 1/2], [1/2, -1/2], [0, 1]],
  ofRows [[1, 0, 0], [1, 1, 1], [1, -1, 1], [0, 0, 1]],
  ofRows [[1, 0, 0, 0], [0, 1, -1, -1], [-1, 1, 1, 0], [0, 0, 0, 1]]⟩
theorem ex824_valid : ex824.LinValid := ⟨rfl, ex824.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.3.3 (8.53): 2 × 3 Winograd with m(p) = p(p − 1)(p² + 1). 5 mults. -/
def ex833 : FC := ⟨2, 3, 4, 5, ofRows [[1, 0], [1/2, 1/2], [1/2, 0], [-1/2, 1/2], [1/2, 1/2]],
  ofRows [[1, 0, 0], [1, 1, 1], [1, 1, -1], [1, 0, -1], [0, 1, 0]],
  ofRows [[1, 0, 0, 0, 0], [-1, 1, 2, 1, -1], [1, 0, -2, 0, 2], [-1, 1, 0, -1, -1]]⟩
theorem ex833_valid : ex833.LinValid := ⟨rfl, ex833.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.3.4 (8.61): 2 × 3 modified Winograd with m(p) = p(p − 1)(p + 1). 4 mults, 7 adds (same matrices as
    Example 8.2.4). -/
def ex834 : FC := ex824
theorem ex834_valid : ex834.LinValid := ex824_valid

/-- Example 8.4.1: 4 × 4 iterated convolution from the 2 × 2 algorithm of Example 8.2.3 at both levels
    (9 multiplications), built by `FC.nest`; see `nest_valid` for the general statement. -/
def ex841 : FC := FC.nest ex823 ex823 2
theorem ex841_valid : ex841.LinValid := nest_valid ex823 ex823 2 (by decide) (by decide) (by decide)
  ex823_valid ex823_valid rfl rfl
theorem ex841_mults : ex841.m = 9 ∧ ex841.N = 4 ∧ ex841.L = 4 := ⟨rfl, rfl, rfl⟩
/-- The nested algorithm is also checked entry by entry. -/
theorem ex841_check : ex841.check linT = true := by decide +kernel

/-- Example 8.5.1 (8.74): 4 × 4 cyclic convolution via CRT with p⁴ − 1 = (p − 1)(p + 1)(p² + 1). 5 mults. -/
def ex851 : FC := ⟨4, 4, 4, 5,
  ofRows [[1/4, 1/4, 1/4, 1/4], [1/4, -1/4, 1/4, -1/4], [1/2, 0, -1/2, 0], [-1/2, 1/2, 1/2, -1/2], [1/2, 1/2, -1/2, -1/2]],
  ofRows [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, 0, -1, 0], [0, 1, 0, -1]],
  ofRows [[1, 1, 1, 0, -1], [1, -1, 1, 1, 0], [1, 1, -1, 0, 1], [1, -1, -1, -1, 0]]⟩
theorem ex851_valid : ex851.Valid (cycT 4) := ex851.valid_of_check _ (by decide +kernel)

/-- Example 8.5.2 (8.79): 3 × 3 linear convolution from the 4 × 4 cyclic one, s = h ⊛ x + h₂x₂(p⁴ − 1). 6 mults. -/
def ex852 : FC := ⟨3, 3, 5, 6,
  ofRows [[1/4, 1/4, 1/4], [1/4, -1/4, 1/4], [1/2, 0, -1/2], [-1/2, 1/2, 1/2], [1/2, 1/2, -1/2], [0, 0, 1]],
  ofRows [[1, 1, 1], [1, -1, 1], [1, 1, -1], [1, 0, -1], [0, 1, 0], [0, 0, 1]],
  ofRows [[1, 1, 1, 0, -1, -1], [1, -1, 1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [1, -1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 1]]⟩
theorem ex852_valid : ex852.LinValid := ⟨rfl, ex852.valid_of_check _ (by decide +kernel)⟩

/-- Example 8.6.1 (8.82): 3 × 3 by inspection, 6 mults, 10 adds; not a Cook–Toom or Winograd instance. -/
def ex861 : FC := ⟨3, 3, 5, 6,
  ofRows [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1]],
  ofRows [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1]],
  ofRows [[1, 0, 0, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-1, 1, -1, 0, 1, 0], [0, -1, -1, 0, 0, 1], [0, 0, 1, 0, 0, 0]]⟩
theorem ex861_valid : ex861.LinValid := ⟨rfl, ex861.valid_of_check _ (by decide +kernel)⟩

/-- The general constructions reproduce the book's choices: Cook–Toom at β = 0, 1, −1 (Example 8.2.1) and modified
    Cook–Toom at β = 0, −1 (Example 8.2.3), with their 3 multiplications, are valid by the general theorems. -/
theorem ex821_general : (cookToom 2 2 (fun i => [0, 1, -1].getD i 0)).LinValid :=
  cookToom_valid 2 2 _ (distinct_of_check _ _ (by decide +kernel))
theorem ex823_general : (modCookToom 2 2 (fun i => [0, -1].getD i 0)).LinValid :=
  modCookToom_valid 2 2 (by decide) (by decide) _ (distinct_of_check _ _ (by decide +kernel))
theorem ex822_general : (cookToom 2 3 (fun i => [0, 1, -1, 2].getD i 0)).LinValid :=
  cookToom_valid 2 3 _ (distinct_of_check _ _ (by decide +kernel))
theorem ex824_general : (modCookToom 2 3 (fun i => [0, 1, -1].getD i 0)).LinValid :=
  modCookToom_valid 2 3 (by decide) (by decide) _ (distinct_of_check _ _ (by decide +kernel))


/-! ### CRT tables of the Winograd examples (8.47), (8.57), Example 8.5.1 and the integer CRT (8.38)–(8.40) -/

namespace RPoly

theorem const_add (a b : Rat) : const a + const b = const (a + b) := by
  ext k; simp only [add_c, const]; split <;> grind

theorem const_one : const 1 = 1 := by ext k; simp [const]

theorem half_twice : const (1/2) + const (1/2) = 1 := by
  rw [const_add, show (1/2 : Rat) + 1/2 = 1 by decide +kernel, const_one]

theorem quarter_four : const (1/4) + const (1/4) + const (1/4) + const (1/4) = 1 := by
  rw [const_add, const_add, const_add, show (1/4 : Rat) + 1/4 + 1/4 + 1/4 = 1 by decide +kernel, const_one]

/-- Example 8.3.3: m(p) = p(p − 1)(p² + 1); the table of Mᵢ, nᵢ, Nᵢ (p. 240) satisfies (8.47). -/
def ex833m : Nat → RPoly := fun i => [X, X - 1, X * X + 1].getD i 0
def ex833N : Nat → RPoly := fun i => [-1, const (1/2), const (1/2) * (X - 1)].getD i 0
def ex833n : Nat → RPoly := fun i => [X * X - X + 1, -(const (1/2)) * (X * X + X + 2), -(const (1/2)) * (X - 2)].getD i 0

theorem ex833_bezout : ∀ i, i < 3 → ex833N i * Mexcept 3 ex833m i + ex833n i * ex833m i = 1 := by
  have h := half_twice
  intro i hi
  match i, hi with
  | 0, _ => simp [ex833N, ex833n, ex833m, Mexcept, pprod]; grind
  | 1, _ => simp [ex833N, ex833n, ex833m, Mexcept, pprod]; grind
  | 2, _ => simp [ex833N, ex833n, ex833m, Mexcept, pprod]; grind

theorem ex833_modulus : pprod 3 ex833m = X * X * X * X - X * X * X + X * X - X := by
  simp [ex833m, pprod]; grind

/-- Example 8.3.4: m(p) = p(p − 1)(p + 1) (p. 243). -/
def ex834m : Nat → RPoly := fun i => [X, X - 1, X + 1].getD i 0
def ex834N : Nat → RPoly := fun i => [-1, const (1/2), const (1/2)].getD i 0
def ex834n : Nat → RPoly := fun i => [X, -(const (1/2)) * (X + 2), -(const (1/2)) * (X - 2)].getD i 0

theorem ex834_bezout : ∀ i, i < 3 → ex834N i * Mexcept 3 ex834m i + ex834n i * ex834m i = 1 := by
  have h := half_twice
  intro i hi
  match i, hi with
  | 0, _ => simp [ex834N, ex834n, ex834m, Mexcept, pprod]; grind
  | 1, _ => simp [ex834N, ex834n, ex834m, Mexcept, pprod]; grind
  | 2, _ => simp [ex834N, ex834n, ex834m, Mexcept, pprod]; grind

/-- Example 8.5.1: p⁴ − 1 = (p − 1)(p + 1)(p² + 1) (p. 246). -/
def ex851m : Nat → RPoly := fun i => [X - 1, X + 1, X * X + 1].getD i 0
def ex851N : Nat → RPoly := fun i => [const (1/4), -(const (1/4)), -(const (1/2))].getD i 0
def ex851n : Nat → RPoly := fun i =>
  [-(const (1/4)) * (X * X + 2 * X + 3), const (1/4) * (X * X - 2 * X + 3), const (1/2)].getD i 0

theorem ex851_bezout : ∀ i, i < 3 → ex851N i * Mexcept 3 ex851m i + ex851n i * ex851m i = 1 := by
  have h := half_twice
  have h4 := quarter_four
  intro i hi
  match i, hi with
  | 0, _ => simp [ex851N, ex851n, ex851m, Mexcept, pprod]; grind
  | 1, _ => simp [ex851N, ex851n, ex851m, Mexcept, pprod]; grind
  | 2, _ => simp [ex851N, ex851n, ex851m, Mexcept, pprod]; grind

theorem ex851_modulus : pprod 3 ex851m = X * X * X * X - 1 := by simp [ex851m, pprod]; grind

end RPoly

/-- Theorem 8.3.1 with moduli 3, 4, 5 (8.38)–(8.39): every 0 ≤ c < 60 is (−20c₀ − 15c₁ − 24c₂) mod 60, and
    Example 8.3.1 (c = 17). -/
theorem crt_int_345 : ∀ c, c < 60 → (((-20) * ((c % 3 : Nat) : Int) - 15 * ((c % 4 : Nat) : Int) -
    24 * ((c % 5 : Nat) : Int)) % 60) = c := by decide
theorem ex831 : ((-20 * 2 - 15 * 1 - 24 * 2 : Int) % 60) = 17 := by decide

end FastConv
end DSP
