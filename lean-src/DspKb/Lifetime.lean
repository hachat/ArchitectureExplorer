import DspKb.Folding

/-!
# Lifetime analysis and register allocation (Parhi §6.3, pp. 157–163 [pdf 173–179])

A *variable* is a pair `(T_input, T_output)` of cycles: it is produced in cycle `T_input` and consumed in cycle
`T_output`. Book convention (p. 158): it is **not** live in the cycle it is produced and **is** live in the cycle it is
consumed, so it occupies a register in the cycles `T_input + 1, …, T_output`.

A DSP program is periodic with period `N`: the variable of iteration `k` lives `kN` cycles later. The objects of
lifetime analysis are:

* `linLive vars t`: the **linear lifetime chart** of one iteration (Fig. 6.7(a)): live variables in cycle `t`.
* `liveInst N vars t`: the variable *instances* `(i, k)` (variable `i` of iteration `k`) live in cycle `t` when all
  iterations run (Fig. 6.7(b)); its length is the periodic linear chart (Fig. 6.7(c), Fig. 6.8).
* `DSP.Fold.liveAt N vars j`: the **circular lifetime chart** (Fig. 6.9): live variables at the time partition
  `j = t mod N`, folding every cycle of every lifetime onto the circle; `DSP.Fold.maxLive` is its maximum.

Theorems:

* `registers_ge_live`: any register allocation (a register for every live instance in every cycle, distinct for
  distinct instances, below `R`) needs `R ≥ |liveInst N vars t|` in every cycle `t`, so `R ≥` the periodic chart.
* `liveInst_nodup` and `registers_achieve`: allocating the live instances of a cycle to registers `0, 1, …` in order
  is a valid allocation with exactly `|liveInst N vars t|` registers (data may move between registers, as in
  forward-backward allocation, §6.3.2), so the bound is tight.
* By `decide` on the book's examples: Fig. 6.7 (2 registers ignoring periodicity, 3 with N = 6), Table 6.3 / Figs. 6.8
  and 6.9 (3 × 3 matrix transposer, 4 registers), Table 6.4 / Fig. 6.14 (biquad, 2 registers): in steady state the
  periodic linear chart equals the circular chart cycle by cycle, and its maximum is `maxLive`.
-/

namespace DSP
namespace Life

open DSP.Fold (liveAt maxLive)

/-- Variable `v = (T_input, T_output)` is live in cycle `t` (linear chart, one iteration). -/
def liveIn (v : Nat × Nat) (t : Nat) : Bool := v.1 < t && t ≤ v.2

/-- Linear lifetime chart (Fig. 6.7(a)): the number of live variables of one iteration in cycle `t`. -/
def linLive (vars : List (Nat × Nat)) (t : Nat) : Nat := (vars.filter (fun v => liveIn v t)).length

/-- Instance `(i, k)` = variable `i` of iteration `k`; it lives `kN` cycles after iteration 0's copy. -/
def instLive (N : Nat) (v : Nat × Nat) (k t : Nat) : Bool := v.1 + k * N < t && t ≤ v.2 + k * N

/-- The instances live in cycle `t` (iterations `k ≤ t`; later ones are not produced yet when `N ≥ 1`). -/
def liveInst (N : Nat) (vars : List (Nat × Nat)) (t : Nat) : List (Nat × Nat) :=
  (List.range vars.length).flatMap fun i =>
    ((List.range (t + 1)).filter (fun k => instLive N (vars.getD i (0, 0)) k t)).map (fun k => (i, k))

/-- Periodic linear lifetime chart (Fig. 6.7(c), Fig. 6.8): live instances in cycle `t`. -/
def periodicLive (N : Nat) (vars : List (Nat × Nat)) (t : Nat) : Nat := (liveInst N vars t).length

/-- A register allocation gives every instance a register in every cycle. It is valid in cycle `t` with `R` registers
    if the live instances get distinct registers, all below `R`. -/
def ValidAt (N : Nat) (vars : List (Nat × Nat)) (reg : Nat × Nat → Nat → Nat) (R t : Nat) : Prop :=
  ((liveInst N vars t).map (fun p => reg p t)).Nodup ∧ ∀ p ∈ liveInst N vars t, reg p t < R

/-- Pigeonhole: a list of distinct naturals below `R` has at most `R` elements. -/
theorem nodup_length_le : ∀ (R : Nat) (m : List Nat), m.Nodup → (∀ x ∈ m, x < R) → m.length ≤ R
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | R + 1, m, hn, h => by
    have hn' : (m.erase R).Nodup := hn.erase R
    have hb : ∀ x ∈ m.erase R, x < R := by
      intro x hx
      have hne : x ≠ R := ((List.Nodup.mem_erase_iff hn).1 hx).1
      have := h x ((List.Nodup.mem_erase_iff hn).1 hx).2
      omega
    have ih := nodup_length_le R (m.erase R) hn' hb
    by_cases hm : R ∈ m
    · rw [List.length_erase_of_mem hm] at ih; omega
    · rw [List.erase_of_not_mem hm] at ih; omega

/-- Lower bound (§6.3.1): every valid allocation uses at least as many registers as there are live instances. -/
theorem registers_ge_live {N : Nat} {vars : List (Nat × Nat)} {reg : Nat × Nat → Nat → Nat} {R t : Nat}
    (h : ValidAt N vars reg R t) : periodicLive N vars t ≤ R := by
  have := nodup_length_le R _ h.1 (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact h.2 p hp)
  simpa [periodicLive] using this

/-- If an allocation is valid in every cycle of a window, it needs at least the window's maximum. -/
theorem registers_ge_window {N : Nat} {vars : List (Nat × Nat)} {reg : Nat × Nat → Nat → Nat} {R : Nat}
    (ts : List Nat) (h : ∀ t ∈ ts, ValidAt N vars reg R t) : ∀ t ∈ ts, periodicLive N vars t ≤ R :=
  fun t ht => registers_ge_live (h t ht)

/-- The live instances of a cycle are distinct. -/
theorem liveInst_nodup (N : Nat) (vars : List (Nat × Nat)) (t : Nat) : (liveInst N vars t).Nodup := by
  unfold liveInst List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.pairwise_map]
    exact (List.nodup_range.sublist (List.filter_sublist)).imp (fun h1 h2 => h1 (Prod.mk.inj h2).2)
  · refine List.nodup_range.imp_of_mem ?_
    intro i j _ _ hij p hp q hq hpq
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hq
    exact hij (Prod.mk.inj hpq).1

/-- Allocation in cycle order: the `n`-th live instance of cycle `t` is in register `n`. -/
def orderAlloc (N : Nat) (vars : List (Nat × Nat)) (p : Nat × Nat) (t : Nat) : Nat := (liveInst N vars t).idxOf p

theorem idxOf_getElem_nodup : ∀ (l : List (Nat × Nat)), l.Nodup → ∀ (n : Nat) (h : n < l.length), l.idxOf l[n] = n
  | [], _, n, h => absurd h (Nat.not_lt_zero n)
  | a :: l, hl, 0, _ => by simp
  | a :: l, hl, n + 1, h => by
    have hnot : a ∉ l := (List.nodup_cons.1 hl).1
    have hne : (a == l[n]'(by simp at h; omega)) = false := by
      apply beq_false_of_ne; intro he; exact hnot (he ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ]
    rw [List.idxOf_cons, hne]
    simp only [cond_false]
    rw [idxOf_getElem_nodup l (List.nodup_cons.1 hl).2 n]

theorem map_idxOf_nodup : ∀ (l : List (Nat × Nat)), l.Nodup → (l.map (fun p => l.idxOf p)) = List.range l.length := by
  intro l hl
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact idxOf_getElem_nodup l hl n (by simpa using h1)

/-- Tightness: the cycle-order allocation is valid with exactly `periodicLive N vars t` registers. -/
theorem registers_achieve (N : Nat) (vars : List (Nat × Nat)) (t : Nat) :
    ValidAt N vars (orderAlloc N vars) (periodicLive N vars t) t := by
  have hn := liveInst_nodup N vars t
  refine ⟨?_, ?_⟩
  · show ((liveInst N vars t).map (fun p => (liveInst N vars t).idxOf p)).Nodup
    rw [map_idxOf_nodup _ hn]; exact List.nodup_range
  · intro p hp
    exact List.idxOf_lt_length_of_mem hp

/-- Minimum registers in cycle `t`: the lower bound is attained. -/
theorem min_registers_at (N : Nat) (vars : List (Nat × Nat)) (t : Nat) :
    (∃ reg, ValidAt N vars reg (periodicLive N vars t) t) ∧
    ∀ reg R, ValidAt N vars reg R t → periodicLive N vars t ≤ R :=
  ⟨⟨_, registers_achieve N vars t⟩, fun _ _ h => registers_ge_live h⟩

/-- Steady state: from cycle `T` on (all of iteration 0's variables are dead), the periodic chart repeats with period N.
    `steady N vars T` lists one period of it. -/
def steady (N : Nat) (vars : List (Nat × Nat)) (T : Nat) : List Nat := (List.range N).map (fun j => periodicLive N vars (T + j))

/-- The circular chart as a list over the partitions 0 … N − 1 (Fig. 6.9). -/
def circular (N : Nat) (vars : List (Nat × Nat)) : List Nat := (List.range N).map (liveAt N vars)

/-! ### Steady state: the circular chart, and minimum registers = maxLive -/

theorem length_filter_or {α} (p q : α → Bool) (h : ∀ x, ¬(p x = true ∧ q x = true)) :
    ∀ l : List α, (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length
  | [] => rfl
  | x :: l => by
    have ih := length_filter_or p q h l
    have hx := h x
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- In `range (t+1)` exactly one k has t = d + k·N when d ≤ t and d ≡ t (mod N), none otherwise. -/
theorem count_hit (N d t : Nat) (hN : 0 < N) (hd : d ≤ t) :
    ((List.range (t + 1)).filter (fun k => t == d + k * N)).length = if d % N = t % N then 1 else 0 := by
  by_cases hm : d % N = t % N
  · rw [if_pos hm]
    have h0 : (t - d) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    have hk : t = d + (t - d) / N * N := by
      have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0); omega
    have hlt : (t - d) / N < t + 1 := by
      have := Nat.div_le_self (t - d) N; omega
    have hf : (List.range (t + 1)).filter (fun k => t == d + k * N) = (List.range (t + 1)).filter (· == (t - d) / N) := by
      apply List.filter_congr; intro k _
      apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]
      constructor
      · intro h; rw [hk] at h; exact Nat.eq_of_mul_eq_mul_right hN (by omega)
      · intro h; rw [h]; exact hk
    rw [hf, ← List.countP_eq_length_filter, ← List.count, List.nodup_range.count, if_pos (List.mem_range.2 hlt)]
  · rw [if_neg hm]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro k _ h
    apply hm; rw [beq_iff_eq] at h; rw [h, Nat.add_mul_mod_self_right]

/-- One variable `(a, b)` with `b ≤ t`: its live instances in cycle `t` are its live cycles ≡ t (mod N). -/
theorem inst_count (N t a : Nat) (hN : 0 < N) : ∀ d, a + d ≤ t →
    ((List.range (t + 1)).filter (fun k => instLive N (a, a + d) k t)).length =
    ((List.range d).filter (fun i => (a + 1 + i) % N == t % N)).length
  | 0, _ => by
    simp only [List.range_zero, List.filter_nil, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro k _ h; simp [instLive] at h; omega
  | d + 1, hd => by
    have ih := inst_count N t a hN d (by omega)
    have hsplit : (List.range (t + 1)).filter (fun k => instLive N (a, a + (d + 1)) k t) =
        (List.range (t + 1)).filter (fun k => instLive N (a, a + d) k t || (t == (a + d + 1) + k * N)) := by
      apply List.filter_congr; intro k _
      rw [Bool.eq_iff_iff]; simp only [instLive, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro ⟨h1, h2⟩; by_cases h3 : t ≤ a + d + k * N
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr (by omega)
      · intro h; rcases h with ⟨h1, h2⟩ | h
        · exact ⟨h1, by omega⟩
        · constructor <;> omega
    rw [hsplit, length_filter_or _ _ (by
        intro k ⟨h1, h2⟩; simp only [instLive, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2; omega) _,
      ih, count_hit N (a + d + 1) t hN (by omega), List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have : a + 1 + d = a + d + 1 := by omega
    rw [this]; split <;> simp_all

theorem map_range_getD {β} (l : List (Nat × Nat)) (f : Nat × Nat → β) :
    (List.range l.length).map (fun i => f (l.getD i (0, 0))) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

/-- **The circular chart is the steady state of the periodic linear chart** (§6.3.1, Figs. 6.7(c), 6.8, 6.9): once every
    variable of iteration 0 is dead (t ≥ every T_output), the live instances in cycle t number liveAt N vars (t mod N). -/
theorem periodicLive_steady (N : Nat) (vars : List (Nat × Nat)) (t : Nat) (hN : 0 < N)
    (hv : ∀ v ∈ vars, v.1 ≤ v.2 ∧ v.2 ≤ t) : periodicLive N vars t = liveAt N vars (t % N) := by
  unfold periodicLive liveInst liveAt
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [map_range_getD vars (fun v => ((List.range (t + 1)).filter (fun k => instLive N v k t)).length)]
  congr 1
  apply List.map_congr_left
  intro v hvm
  obtain ⟨h1, h2⟩ := hv v hvm
  obtain ⟨a, b⟩ := v
  simp only at h1 h2 ⊢
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [inst_count N t a hN d h2]; simp

theorem foldl_max_le (R : Nat) : ∀ (l : List Nat) (a : Nat), a ≤ R → (∀ x ∈ l, x ≤ R) → l.foldl max a ≤ R
  | [], _, ha, _ => ha
  | x :: l, a, ha, h => foldl_max_le R l (max a x) (Nat.max_le.2 ⟨ha, h x (List.mem_cons_self ..)⟩)
    (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ∈ l ∨ x ≤ a) → x ≤ l.foldl max a
  | [], _, _, h => by simpa using h
  | y :: l, a, x, h => le_foldl_max l (max a y) x (by
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _)))

theorem liveAt_le_maxLive (N : Nat) (vars : List (Nat × Nat)) (j : Nat) (hj : j < N) : liveAt N vars j ≤ maxLive N vars :=
  le_foldl_max _ 0 _ (Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

/-- **Minimum registers = maxLive** (§6.3.1–6.3.2). Let every variable be dead by cycle T. (1) An allocation valid in every
    cycle from T on needs at least `maxLive N vars` registers. (2) The cycle-order allocation is valid in every such cycle
    with `maxLive N vars` registers. -/
theorem min_registers_eq_maxLive (N : Nat) (vars : List (Nat × Nat)) (T : Nat) (hN : 0 < N)
    (hv : ∀ v ∈ vars, v.1 ≤ v.2 ∧ v.2 ≤ T) :
    (∀ reg R, (∀ t, T ≤ t → ValidAt N vars reg R t) → maxLive N vars ≤ R) ∧
    (∀ t, T ≤ t → ValidAt N vars (orderAlloc N vars) (maxLive N vars) t) := by
  have hs : ∀ t, T ≤ t → periodicLive N vars t = liveAt N vars (t % N) := fun t ht =>
    periodicLive_steady N vars t hN (fun v hm => ⟨(hv v hm).1, Nat.le_trans (hv v hm).2 ht⟩)
  refine ⟨fun reg R h => ?_, fun t ht => ?_⟩
  · apply foldl_max_le R _ 0 (Nat.zero_le R)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    have ht : T ≤ N * T + j := by
      have : T ≤ N * T := Nat.le_mul_of_pos_left T hN
      omega
    have hmod : (N * T + j) % N = j := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj'
    have := registers_ge_live (h _ ht)
    rw [hs _ ht, hmod] at this; exact this
  · have hv' := registers_achieve N vars t
    refine ⟨hv'.1, fun p hp => Nat.lt_of_lt_of_le (hv'.2 p hp) ?_⟩
    rw [hs t ht]; exact liveAt_le_maxLive N vars _ (Nat.mod_lt _ hN)

/-! ### Fig. 6.7: a, b, c live in 1–4, 2–7, 5–7 (produced in 0, 1, 4) -/

def fig67 : List (Nat × Nat) := [(0, 4), (1, 7), (4, 7)]

/-- Fig. 6.7(a): 1, 2, 2, 2, 2, 2, 2 live variables in cycles 1–7, so 2 registers ignoring periodicity. -/
theorem fig67a : (List.range 7).map (fun t => linLive fig67 (t + 1)) = [1, 2, 2, 2, 2, 2, 2] := by decide

/-- Fig. 6.7(c), N = 6: cycle 7 has 2 + 1 = 3 live variables; the steady state needs 3 registers. -/
theorem fig67c : periodicLive 6 fig67 7 = 3 ∧ steady 6 fig67 12 = [2, 3, 2, 2, 2, 2] ∧
    circular 6 fig67 = [2, 3, 2, 2, 2, 2] ∧ maxLive 6 fig67 = 3 := by decide

/-! ### Table 6.3: the 3 × 3 matrix transposer, N = 9 (Figs. 6.8, 6.9) -/

/-- Life periods a … i of Table 6.3 (after adding the latency 4). -/
def table63 : List (Nat × Nat) := [(0, 4), (1, 7), (2, 10), (3, 5), (4, 8), (5, 11), (6, 6), (7, 9), (8, 12)]

/-- Fig. 6.8 (cycles 0–12: 0, 1, 2, 3, 4, 4, 4, 4, 4, 4+0, 3+1, 2+2, 1) and Fig. 6.9 (4 live in every partition):
    4 registers. -/
theorem fig68 : (List.range 13).map (fun t => linLive table63 t) = [0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 3, 2, 1] ∧
    steady 9 table63 18 = circular 9 table63 ∧ circular 9 table63 = [4, 4, 4, 4, 4, 4, 4, 4, 4] ∧
    maxLive 9 table63 = 4 := by decide

/-! ### Table 6.4: the folded biquad, N = 4 (Fig. 6.14) -/

theorem fig614 : steady 4 (Fold.biquad.lifetimes Fold.biquadEdgesRetimed [1, 2, 3, 4, 5, 6, 7, 8]) 12 =
      circular 4 (Fold.biquad.lifetimes Fold.biquadEdgesRetimed [1, 2, 3, 4, 5, 6, 7, 8]) ∧
    maxLive 4 (Fold.biquad.lifetimes Fold.biquadEdgesRetimed [1, 2, 3, 4, 5, 6, 7, 8]) = 2 := by decide

end Life
end DSP
