/-
  Part 8: the general transposition theorem for SFGs.

  Parhi §1.4.2, printed p. 35 [pdf 52]: "Linear SFGs can be transformed into different forms without
  changing the system functions. Flow graph reversal or transposition is one of these transformations
  and is applicable to single-input—single-output systems … The resulting SFG maintains the same
  system functionality." The book states this without proof. Here it is proved for EVERY SISO SFG
  whose input node is a source (no branch enters it) and whose output node is a sink (no branch
  leaves it). No acyclicity is needed for the fuel-bounded semantics used throughout this library.

  Proof idea (Mason / Tellegen in path form): the signal at a node is the sum, over all walks from
  the input, of (product of gains) · z^-(sum of delays) applied to x. A walk of the transposed graph
  from its input (old output) to its output (old input) is a walk of the original graph read
  backwards, with the same gains and delays. So both outputs are the same sum.

  The FIR direct and transposed forms are then one instance: `firTransposedSFG_correct'`.
-/
import DspKb.FIR
import DspKb.FIRDFG

namespace DSP

/-! ### List-sum algebra over Int -/

theorem lsum_zero {β : Type} (L : List β) : (L.map (fun _ => (0 : Int))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem lsum_add {β : Type} (L : List β) (f g : β → Int) :
    (L.map (fun b => f b + g b)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]; omega

theorem lsum_mul {β : Type} (L : List β) (c : Int) (f : β → Int) :
    c * (L.map f).sum = (L.map (fun b => c * f b)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Int.mul_add, ih]

theorem lsum_ite {β : Type} (L : List β) (P : Prop) [Decidable P] (f : β → Int) :
    (if P then (L.map f).sum else 0) = (L.map (fun b => if P then f b else 0)).sum := by
  by_cases h : P <;> simp [h, lsum_zero]

theorem lsum_swap {β γ : Type} (L1 : List β) (L2 : List γ) (F : β → γ → Int) :
    (L1.map (fun a => (L2.map (fun b => F a b)).sum)).sum =
      (L2.map (fun b => (L1.map (fun a => F a b)).sum)).sum := by
  induction L1 with
  | nil => simp [lsum_zero]
  | cons a L1 ih => simp [ih, lsum_add]

theorem lsum_congr {β : Type} (L : List β) (f g : β → Int) (h : ∀ b ∈ L, f b = g b) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

/-! ### The delay operator is linear -/

theorem delay_lsum {β : Type} (d : Nat) (L : List β) (F : β → Signal Int) (n : Nat) :
    delay d (fun m => (L.map (fun b => F b m)).sum) n = (L.map (fun b => delay d (F b) n)).sum := by
  by_cases h : d ≤ n <;> simp [delay, h, lsum_zero]

theorem delay_ite_mul (d : Nat) (P : Prop) [Decidable P] (c : Int) (Y : Signal Int) (n : Nat) :
    delay d (fun m => if P then c * Y m else 0) n = if P then c * delay d Y n else 0 := by
  by_cases hP : P <;> by_cases h : d ≤ n <;> simp [delay, hP, h]

@[simp] theorem delay_zero_sig (d n : Nat) : delay d (fun _ => (0 : Int)) n = 0 := by
  by_cases h : d ≤ n <;> simp [delay, h]

theorem delay_ite (d : Nat) (P : Prop) [Decidable P] (Y : Signal Int) (n : Nat) :
    delay d (fun m => if P then Y m else 0) n = if P then delay d Y n else 0 := by
  by_cases hP : P <;> by_cases h : d ≤ n <;> simp [delay, hP, h]

namespace SFG

/-! ### Walk sums -/

/-- `walkSum bs s x m k`: the sum over all walks of exactly `m` branches from node `s` to node `k`
    of (product of gains) · z^-(sum of delays) x. Built by extending walks at their END. -/
def walkSum (bs : List (Branch Int)) (s : Nat) (x : Signal Int) : Nat → Nat → Signal Int
  | 0, k => fun n => if k = s then x n else 0
  | m + 1, k => fun n =>
      (bs.map (fun b => if b.dst = k then b.gain * delay b.delay (walkSum bs s x m b.src) n else 0)).sum

/-- The same sum over walks of `m` branches from node `k` to node `t`, built by extending walks at
    their START. -/
def walkSumBack (bs : List (Branch Int)) (t : Nat) (x : Signal Int) : Nat → Nat → Signal Int
  | 0, k => fun n => if k = t then x n else 0
  | m + 1, k => fun n =>
      (bs.map (fun b => if b.src = k then b.gain * delay b.delay (walkSumBack bs t x m b.dst) n else 0)).sum

/-- Walks can also be extended at the start: the first branch leaves `s`. -/
theorem walkSum_front (bs : List (Branch Int)) (s : Nat) (x : Signal Int) (m k n : Nat) :
    walkSum bs s x (m + 1) k n =
      (bs.map (fun b => if b.src = s then b.gain * delay b.delay (walkSum bs b.dst x m k) n else 0)).sum := by
  induction m generalizing k n with
  | zero =>
    simp only [walkSum]
    apply lsum_congr
    intro b _
    by_cases h1 : b.dst = k <;> by_cases h2 : b.src = s <;>
      simp [h1, h2, delay_ite] <;> simp_all [eq_comm]
  | succ m ih =>
    have ih' : ∀ k', walkSum bs s x (m + 1) k' = fun n' =>
        (bs.map (fun b => if b.src = s then b.gain * delay b.delay (walkSum bs b.dst x m k') n' else 0)).sum := by
      intro k'; funext n'; exact ih k' n'
    -- both sides equal the double sum of T b c over (first branch b, last branch c)
    let T : Branch Int → Branch Int → Int := fun b c =>
      if b.src = s ∧ c.dst = k then
        b.gain * c.gain * delay (b.delay + c.delay) (walkSum bs b.dst x m c.src) n else 0
    have hL : walkSum bs s x (m + 1 + 1) k n = (bs.map (fun c => (bs.map (fun b => T b c)).sum)).sum := by
      show (bs.map (fun c => if c.dst = k then c.gain * delay c.delay (walkSum bs s x (m + 1) c.src) n else 0)).sum = _
      apply lsum_congr
      intro c _
      rw [ih' c.src, delay_lsum]
      by_cases hc : c.dst = k
      · simp only [hc, if_true, T, and_true]
        rw [lsum_mul]
        apply lsum_congr
        intro b _
        rw [delay_ite_mul]
        by_cases hb : b.src = s
        · simp only [hb, if_true, delay_delay]
          rw [Nat.add_comm c.delay b.delay, ← Int.mul_assoc, Int.mul_comm c.gain b.gain]
        · simp [hb]
      · simp [hc, T, lsum_zero]
    have hR : (bs.map (fun b => if b.src = s then b.gain * delay b.delay (walkSum bs b.dst x (m + 1) k) n else 0)).sum
        = (bs.map (fun b => (bs.map (fun c => T b c)).sum)).sum := by
      apply lsum_congr
      intro b _
      by_cases hb : b.src = s
      · simp only [hb, if_true, T, true_and]
        show b.gain * delay b.delay (fun n' => (bs.map (fun c => if c.dst = k then c.gain * delay c.delay (walkSum bs b.dst x m c.src) n' else 0)).sum) n = _
        rw [delay_lsum, lsum_mul]
        apply lsum_congr
        intro c _
        rw [delay_ite_mul]
        by_cases hc : c.dst = k
        · simp only [hc, if_true, delay_delay]
          rw [← Int.mul_assoc]
        · simp [hc]
      · simp [hb, T, lsum_zero]
    rw [hL, hR, lsum_swap]

/-- Extending at the end and extending at the start count the same walks. -/
theorem walkSum_eq_back (bs : List (Branch Int)) (x : Signal Int) (m : Nat) :
    ∀ s t, walkSum bs s x m t = walkSumBack bs t x m s := by
  induction m with
  | zero => intro s t; funext n; simp [walkSum, walkSumBack, eq_comm]
  | succ m ih =>
    intro s t; funext n
    rw [walkSum_front]
    simp only [walkSumBack, ih]

/-- Branch reversal used by `SFG.transpose`. -/
def Branch.swap (b : Branch Int) : Branch Int := { b with src := b.dst, dst := b.src }

/-- Walks of the reversed graph from `t` are walks of the original graph into `t`, read backwards. -/
theorem walkSum_swap (bs : List (Branch Int)) (t : Nat) (x : Signal Int) (m : Nat) :
    ∀ k, walkSum (bs.map Branch.swap) t x m k = walkSumBack bs t x m k := by
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k; funext n
    simp [walkSum, walkSumBack, List.map_map, Function.comp_def, Branch.swap, ih]

/-! ### Node signals are walk sums -/

/-- If no branch enters the input node, the signal at node `k` after `f` unfoldings is the sum of the
    walk sums of length `< f` from the input to `k`. -/
theorem nodeSignal_eq_walks (g : SFG Int) (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (x : Signal Int) :
    ∀ f k n, g.nodeSignal x f k n = sumTo f (fun m => walkSum g.branches g.input x m k n) := by
  intro f
  induction f with
  | zero => intro k n; rfl
  | succ f ih =>
    intro k n
    rw [sumTo_succ_front]
    by_cases hk : k = g.input
    · subst hk
      rw [SFG.nodeSignal_input]
      have : sumTo f (fun m => walkSum g.branches g.input x (m + 1) g.input n) = 0 := by
        apply sumTo_eq_zero
        intro m _
        simp only [walkSum]
        rw [lsum_congr _ _ (fun _ => 0) (fun b hb => by simp [hsrc b hb])]
        exact lsum_zero _
      rw [this]; simp [walkSum]
    · rw [SFG.nodeSignal_succ g x f k n hk]
      have h0 : walkSum g.branches g.input x 0 k n = 0 := by simp [walkSum, hk]
      rw [h0, Int.zero_add]
      have ih' : ∀ k', g.nodeSignal x f k' = fun n' => sumTo f (fun m => walkSum g.branches g.input x m k' n') := by
        intro k'; funext n'; exact ih k' n'
      simp only [sumTo, walkSum]
      rw [lsum_swap]
      apply lsum_congr
      intro b _
      rw [ih' b.src]
      simp only [sumTo]
      rw [delay_lsum, lsum_mul, lsum_ite]

/-! ### The general transposition theorem -/

theorem transpose_branches (g : SFG Int) : g.transpose.branches = g.branches.map Branch.swap := rfl

/-- **Transposition theorem.** For every single-input single-output SFG whose input node has no
    incoming branch and whose output node has no outgoing branch, the transposed SFG (all branches
    reversed, input and output exchanged, gains and delays kept) computes the same output for every
    input signal: it has the same transfer function. -/
theorem transpose_response (g : SFG Int)
    (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (hsink : ∀ b ∈ g.branches, b.src ≠ g.output)
    (x : Signal Int) : g.transpose.response x = g.response x := by
  have hsrcT : ∀ b ∈ g.transpose.branches, b.dst ≠ g.transpose.input := by
    intro b hb
    simp only [transpose, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact hsink b0 hb0
  funext n
  simp only [response]
  rw [nodeSignal_eq_walks g hsrc x, nodeSignal_eq_walks _ hsrcT x]
  apply congrArg
  funext m
  show walkSum (g.branches.map Branch.swap) g.output x m g.input n = _
  rw [walkSum_swap, ← walkSum_eq_back]

/-- Transposition as an equality of algorithms (systems). -/
theorem transpose_same_system (g : SFG Int)
    (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (hsink : ∀ b ∈ g.branches, b.src ≠ g.output) :
    g.transpose.response = g.response := by
  funext x; exact transpose_response g hsrc hsink x

end SFG

/-! ### The FIR direct and transposed forms are one instance -/

theorem firDirect_source (b : List Int) :
    ∀ br ∈ (firDirectSFG b).branches, br.dst ≠ (firDirectSFG b).input := by
  intro br hbr
  simp [firDirectSFG] at hbr ⊢
  rcases hbr with h | ⟨i, _, rfl⟩ | ⟨k, _, rfl⟩ | ⟨i, _, rfl⟩ | h <;> (try subst h) <;> simp <;> omega

theorem firDirect_sink (b : List Int) :
    ∀ br ∈ (firDirectSFG b).branches, br.src ≠ (firDirectSFG b).output := by
  intro br hbr
  simp [firDirectSFG] at hbr ⊢
  rcases hbr with h | ⟨i, _, rfl⟩ | ⟨k, _, rfl⟩ | ⟨i, _, rfl⟩ | h <;> (try subst h) <;> simp <;> omega

/-- The transposed (data-broadcast) FIR form, re-derived from the general theorem: it needs only the
    direct-form proof and the source/sink property of the direct form. -/
theorem firTransposedSFG_correct' (b : List Int) (hM : 0 < b.length) (x : Signal Int) :
    (firTransposedSFG b).response x = firSpec b x := by
  rw [firTransposedSFG, SFG.transpose_response _ (firDirect_source b) (firDirect_sink b)]
  exact firDirectSFG_correct b hM x

/-! ### DFGs with arbitrary node functions: linear vs nonlinear

A DFG node may compute any function of its (delayed) input data. `FnDFG` is that general DFG; a DFG
is *linear* when every node multiplies the sum of its inputs by a constant (`IsLinearWith`). Linear
DFGs are a subclass, not a separate type. A linear DFG is an SFG (`toSFG`, same response), so it is
transposed at the SFG level; for a nonlinear DFG transposition can change the algorithm. -/

/-- A single-input single-output DFG whose node `v` applies `fn v` to the sum of its delayed inputs. -/
structure FnDFG where
  numNodes : Nat
  input    : Nat
  output   : Nat
  edges    : List DFGEdge
  fn       : Nat → Int → Int

namespace FnDFG

/-- Data-driven evaluation, fuel-bounded (exact for acyclic DFGs with fuel = number of nodes). -/
def eval (g : FnDFG) (x : Signal Int) : Nat → Nat → Signal Int
  | 0, _ => fun _ => 0
  | f + 1, v => fun n =>
      if v = g.input then x n
      else g.fn v ((g.edges.map (fun e => if e.dst = v then delay e.delay (eval g x f e.src) n else 0)).sum)

def response (g : FnDFG) (x : Signal Int) : Signal Int := g.eval x g.numNodes g.output

/-- Linear DFG: node `v` computes `c v · (sum of inputs)` (adders have `c v = 1`). -/
def IsLinearWith (g : FnDFG) (c : Nat → Int) : Prop := ∀ v a, g.fn v a = c v * a

/-- The SFG of a linear DFG: edge `U → V` with `w` delays becomes the branch `U → V` with
    transmittance `c V · z^-w`. -/
def toSFG (g : FnDFG) (c : Nat → Int) : SFG Int :=
  { numNodes := g.numNodes, input := g.input, output := g.output,
    branches := g.edges.map (fun e => ⟨e.src, e.dst, c e.dst, e.delay⟩) }

theorem toSFG_eval (g : FnDFG) (c : Nat → Int) (hlin : g.IsLinearWith c) (x : Signal Int) :
    ∀ f v n, g.eval x f v n = (g.toSFG c).nodeSignal x f v n := by
  intro f
  induction f with
  | zero => intro v n; rfl
  | succ f ih =>
    intro v n
    by_cases hv : v = g.input
    · subst hv; simp [eval, SFG.nodeSignal, toSFG]
    · rw [SFG.nodeSignal_succ _ x f v n hv]
      have ih' : ∀ v', g.eval x f v' = (g.toSFG c).nodeSignal x f v' := by
        intro v'; funext n'; exact ih v' n'
      simp only [eval, hv, if_false, hlin v, ih', toSFG, List.map_map, Function.comp_def]
      rw [lsum_mul]
      apply lsum_congr
      intro e _
      by_cases he : e.dst = v
      · simp [he]
      · simp [he]

/-- A linear DFG and its SFG compute the same algorithm. -/
theorem toSFG_response (g : FnDFG) (c : Nat → Int) (hlin : g.IsLinearWith c) :
    (g.toSFG c).response = g.response := by
  funext x n
  exact (toSFG_eval g c hlin x _ _ n).symm

/-- **Transposition of linear DFGs.** A linear DFG whose input is a source and output is a sink can be
    transposed through its SFG: the transposed SFG computes the same algorithm as the DFG. -/
theorem linear_transpose (g : FnDFG) (c : Nat → Int) (hlin : g.IsLinearWith c)
    (hsrc : ∀ e ∈ g.edges, e.dst ≠ g.input) (hsink : ∀ e ∈ g.edges, e.src ≠ g.output) :
    (g.toSFG c).transpose.response = g.response := by
  rw [SFG.transpose_same_system, toSFG_response g c hlin]
  · intro b hb
    simp only [toSFG, List.mem_map] at hb
    obtain ⟨e, he, rfl⟩ := hb
    exact hsrc e he
  · intro b hb
    simp only [toSFG, List.mem_map] at hb
    obtain ⟨e, he, rfl⟩ := hb
    exact hsink e he

/-- Graph reversal of a DFG: every edge reversed, input and output exchanged, node functions kept. -/
def transpose (g : FnDFG) : FnDFG :=
  { g with input := g.output, output := g.input,
           edges := g.edges.map (fun e => ⟨e.dst, e.src, e.delay⟩) }

/-- Counterexample DFG: x → [square] → [× 2] → y, i.e. y(n) = 2·x(n)². -/
def squareThenDouble : FnDFG :=
  { numNodes := 4, input := 0, output := 3,
    edges := [⟨0, 1, 0⟩, ⟨1, 2, 0⟩, ⟨2, 3, 0⟩],
    fn := fun v a => if v = 1 then a * a else if v = 2 then 2 * a else a }

theorem squareThenDouble_response (x : Signal Int) (n : Nat) :
    squareThenDouble.response x n = 2 * (x n * x n) := by
  simp [response, eval, squareThenDouble, delay]

/-- Its reversal computes (2·x)² = 4·x² instead. -/
theorem squareThenDouble_transpose_response (x : Signal Int) (n : Nat) :
    squareThenDouble.transpose.response x n = (2 * x n) * (2 * x n) := by
  simp [response, eval, squareThenDouble, transpose, delay]

/-- **Transposition needs linearity.** There is a (nonlinear, single-rate) DFG whose reversal computes a
    different algorithm: for the unit impulse the outputs at n = 0 are 2 and 4. -/
theorem transpose_not_preserved_nonlinear :
    ∃ g : FnDFG, g.transpose.response ≠ g.response := by
  refine ⟨squareThenDouble, fun h => ?_⟩
  have h0 := congrFun (congrFun h impulse) 0
  rw [squareThenDouble_response, squareThenDouble_transpose_response] at h0
  simp [impulse] at h0

/-- The counterexample is nonlinear: no constants make it a linear DFG. -/
theorem squareThenDouble_not_linear : ¬ ∃ c, squareThenDouble.IsLinearWith c := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 1
  have h2 := hc 1 2
  simp [squareThenDouble] at h1 h2
  omega

end FnDFG
end DSP
