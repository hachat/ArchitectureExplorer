/-
  Part 27: look-ahead and parallel (block) recursion for recursions of ANY order, linear or not.
  Parhi §10.5, printed p. 339–344 [pdf 352–357].

  Before this file, look-ahead was proved for the first-order filter y(n + 1) = a·y(n) + u(n) only
  (`iir1_lookahead`, `blockIIR1_correct`, Block.lean). The book goes on to higher orders: "parallel processing for
  higher order filters is discussed" (p. 339); Example 10.5.3 (p. 342–343) takes a 2nd-order filter, updates
  y(3k + 3), y(3k + 4) from y(3k), y(3k + 1) inside the loop ("clustered look-ahead", eqs. 10.57–10.58) and computes
  y(3k + 2) incrementally outside it (10.59). Example 10.5.2 (p. 341) is the incremental output of the first-order
  filter.

  1. Any state recursion (`run`): x(n + 1) = F(x(n), u(n)), y(n) = G(x(n), u(n)), any state type, any input and
     output type, F and G arbitrary (nonlinear included). `run_lookahead`: x(n + t) is t steps of F from x(n) on
     u(n), …, u(n + t − 1). `blockRec_correct`: the L-parallel structure with ONE block delay in its loop
     (state X(k) = x(L·k), updated by L steps of F per clock) and the L outputs computed from X(k) by 0 … L − 1
     incremental steps produces y(n) exactly, for every L ≥ 1. This is the highest-scope form of parallel
     recursion: it does not need linearity at all.
  2. What linearity adds is a FIXED loop: for x(n + 1) = A·x(n) + B·u(n) with an N × N matrix A (any order N),
     L steps collapse to one matrix A^L and the input terms Σ_r A^{L−1−r}·B·u(Lk + r) (`lin_lookahead`,
     `blockLin_correct`): the loop holds one block delay and the precomputed matrix A^L, so its iteration bound
     drops by L. For N = 1 this is eq. (10.51), `iir1_lookahead`.
  3. Every N-th order recursion y(n + N) = Σ_{i<N} a_i·y(n + i) + u(n) is such a state recursion with the companion
     matrix (`companion_step`), so it has an L-parallel look-ahead structure for every N and L
     (`blockScalar_correct`).
-/
import DspKb.Block
import DspKb.FastFIR

set_option linter.unusedSectionVars false

namespace DSP
namespace LookAhead

/-! ### 1. Any state recursion, linear or not -/

section General
variable {σ β γ : Type}

/-- The state sequence: x(0) = x₀, x(n + 1) = F(x(n), u(n)). -/
def run (F : σ → β → σ) (x0 : σ) (u : Nat → β) : Nat → σ
  | 0 => x0
  | n + 1 => F (run F x0 u n) (u n)

/-- t steps of F from state x, reading inputs V 0, …, V (t − 1). -/
def steps (F : σ → β → σ) (x : σ) (V : Nat → β) : Nat → σ
  | 0 => x
  | t + 1 => F (steps F x V t) (V t)

/-- **Look-ahead, any recursion**: x(n + t) is t steps from x(n) on u(n), …, u(n + t − 1). -/
theorem run_lookahead (F : σ → β → σ) (x0 : σ) (u : Nat → β) (n t : Nat) :
    run F x0 u (n + t) = steps F (run F x0 u n) (fun r => u (n + r)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, run, ih]; rfl

/-- The block state: X(k) = x(L·k); the loop holds one block delay and applies L steps per clock. -/
def blockState (F : σ → β → σ) (L : Nat) (x0 : σ) (U : Nat → Nat → β) : Nat → σ
  | 0 => x0
  | k + 1 => steps F (blockState F L x0 U k) (fun r => U r k) L

/-- Output phase i of block k: i incremental steps from X(k) (outside the loop), then the output map. -/
def blockOut (F : σ → β → σ) (G : σ → β → γ) (L : Nat) (x0 : σ) (U : Nat → Nat → β) (i k : Nat) : γ :=
  G (steps F (blockState F L x0 U k) (fun r => U r k) i) (U i k)

theorem blockState_correct (F : σ → β → σ) (L : Nat) (x0 : σ) (u : Nat → β) (k : Nat) :
    blockState F L x0 (toBlocks L u) k = run F x0 u (L * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blockState, ih, Nat.mul_succ, run_lookahead]; rfl

/-- **Parallel processing of any recursion**: the L-parallel structure (one block delay in the loop) followed by
    the parallel-to-serial converter outputs y(n) = G(x(n), u(n)) for every n, every L, every F and G. -/
theorem blockRec_correct (F : σ → β → σ) (G : σ → β → γ) (L : Nat) (x0 : σ) (u : Nat → β) :
    fromBlocks L (fun i k => blockOut F G L x0 (toBlocks L u) i k) = fun n => G (run F x0 u n) (u n) := by
  funext n
  simp only [fromBlocks, blockOut]
  rw [blockState_correct]
  have hn := Nat.div_add_mod n L
  have e : run F x0 u n = run F x0 u (L * (n / L) + n % L) := by rw [hn]
  rw [e, run_lookahead]
  simp only [toBlocks]
  rw [hn]

end General

/-! ### 2. Linear state recursions of any order N: a fixed loop matrix A^L -/

/-- N × N matrix times vector (indices below N). -/
def matVec (N : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Nat → Int := fun i => sumTo N (fun j => A i j * x j)

def matMul (N : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int := fun i j => sumTo N (fun k => A i k * B k j)

def idMat : Nat → Nat → Int := fun i j => if i = j then 1 else 0

def matPow (N : Nat) (A : Nat → Nat → Int) : Nat → Nat → Nat → Int
  | 0 => idMat
  | t + 1 => matMul N A (matPow N A t)

theorem matVec_congr (N : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) (h : ∀ j, j < N → x j = y j) (i : Nat) :
    matVec N A x i = matVec N A y i :=
  sumTo_congr N _ _ (fun j hj => by rw [h j hj])

theorem matVec_id (N : Nat) (x : Nat → Int) (i : Nat) (hi : i < N) : matVec N idMat x i = x i := by
  simp only [matVec, idMat]
  rw [sumTo_single N i _ (fun j _ hj => by simp [Ne.symm hj])]
  simp [hi]

theorem matVec_matMul (N : Nat) (A B : Nat → Nat → Int) (x : Nat → Int) (i : Nat) :
    matVec N (matMul N A B) x i = matVec N A (matVec N B x) i := by
  simp only [matVec, matMul]
  have h1 : sumTo N (fun j => sumTo N (fun k => A i k * B k j) * x j)
      = sumTo N (fun j => sumTo N (fun k => A i k * (B k j * x j))) := by
    apply sumTo_congr; intro j _
    rw [← FastFIR.sumTo_mul_right]; apply sumTo_congr; intro k _; rw [Int.mul_assoc]
  rw [h1, FastFIR.sumTo_swap]
  apply sumTo_congr; intro k _
  rw [sumTo_mul]

theorem matVec_add (N : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) (i : Nat) :
    matVec N A (fun j => x j + y j) i = matVec N A x i + matVec N A y i := by
  simp only [matVec, Int.mul_add]; exact sumTo_add N _ _

theorem matVec_smul (N : Nat) (A : Nat → Nat → Int) (c : Int) (x : Nat → Int) (i : Nat) :
    matVec N A (fun j => x j * c) i = matVec N A x i * c := by
  simp only [matVec]; rw [← FastFIR.sumTo_mul_right]; apply sumTo_congr; intro j _; rw [Int.mul_assoc]

theorem matVec_sum (N t : Nat) (A : Nat → Nat → Int) (f : Nat → Nat → Int) (i : Nat) :
    matVec N A (fun j => sumTo t (fun r => f r j)) i = sumTo t (fun r => matVec N A (f r) i) := by
  simp only [matVec]
  have : sumTo N (fun j => A i j * sumTo t (fun r => f r j)) = sumTo N (fun j => sumTo t (fun r => A i j * f r j)) := by
    apply sumTo_congr; intro j _; rw [sumTo_mul]
  rw [this, FastFIR.sumTo_swap]

theorem matPow_succ_apply (N : Nat) (A : Nat → Nat → Int) (t : Nat) (x : Nat → Int) (i : Nat) :
    matVec N (matPow N A (t + 1)) x i = matVec N A (matVec N (matPow N A t) x) i := by
  rw [matPow, matVec_matMul]

/-- One step of the linear state recursion x(n + 1) = A·x(n) + B·u(n). -/
def linStep (N : Nat) (A : Nat → Nat → Int) (B : Nat → Int) (x : Nat → Int) (u : Int) : Nat → Int :=
  fun i => matVec N A x i + B i * u

/-- **Look-ahead, linear, any order N**: t steps from x equal A^t·x + Σ_{r<t} A^{t−1−r}·B·V(r), on every state
    component i < N. For t = L this is the loop update of the L-parallel structure: one matrix A^L, fixed. -/
theorem lin_lookahead (N : Nat) (A : Nat → Nat → Int) (B : Nat → Int) (x : Nat → Int) (V : Nat → Int)
    (t i : Nat) (hi : i < N) :
    steps (linStep N A B) x V t i =
      matVec N (matPow N A t) x i + sumTo t (fun r => matVec N (matPow N A (t - 1 - r)) B i * V r) := by
  induction t generalizing i with
  | zero => simp [steps, matPow, matVec_id N x i hi, sumTo_zero]
  | succ t ih =>
    simp only [steps, linStep]
    rw [matVec_congr N A _ (fun j => matVec N (matPow N A t) x j +
        sumTo t (fun r => matVec N (matPow N A (t - 1 - r)) B j * V r)) (fun j hj => ih j hj) i]
    rw [matVec_add, matVec_sum, ← matPow_succ_apply, sumTo_succ]
    have hB : B i * V t = matVec N (matPow N A (t + 1 - 1 - t)) B i * V t := by
      simp [matPow, matVec_id N B i hi]
    have hs : sumTo t (fun r => matVec N A (fun j => matVec N (matPow N A (t - 1 - r)) B j * V r) i) =
        sumTo t (fun r => matVec N (matPow N A (t + 1 - 1 - r)) B i * V r) := by
      apply sumTo_congr; intro r hr
      rw [matVec_smul, ← matPow_succ_apply]
      congr 3; omega
    rw [hs, hB, Int.add_assoc]

/-- The L-parallel linear block state with the precomputed loop matrix A^L and input matrices A^{L−1−r}·B. -/
def blockLinState (N : Nat) (A : Nat → Nat → Int) (B : Nat → Int) (L : Nat) (x0 : Nat → Int)
    (U : Nat → Nat → Int) : Nat → Nat → Int
  | 0 => x0
  | k + 1 => fun i => matVec N (matPow N A L) (blockLinState N A B L x0 U k) i +
      sumTo L (fun r => matVec N (matPow N A (L - 1 - r)) B i * U r k)

/-- **The closed-form block loop is the recursion**: on every state component i < N, at every block k,
    X(k) = x(L·k). Together with `blockRec_correct` (outputs by incremental steps), the L-parallel structure of
    any N-th order linear recursion is exact. -/
theorem blockLin_correct (N : Nat) (A : Nat → Nat → Int) (B : Nat → Int) (L : Nat) (x0 : Nat → Int)
    (u : Nat → Int) (k i : Nat) (hi : i < N) :
    blockLinState N A B L x0 (toBlocks L u) k i = run (linStep N A B) x0 u (L * k) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, run_lookahead, lin_lookahead N A B _ _ L i hi]
    simp only [blockLinState]
    rw [matVec_congr N _ _ _ (fun j hj => ih j hj) i]
    rfl

/-! ### 3. Scalar recursions of any order N (companion form) -/

/-- Companion matrix of y(n + N) = Σ_{i<N} a_i·y(n + i) + u(n): row i < N − 1 shifts, the last row holds a. -/
def companion (N : Nat) (a : Nat → Int) : Nat → Nat → Int :=
  fun i j => if i + 1 < N then (if j = i + 1 then 1 else 0) else a j

/-- Input vector: u enters the last component only. -/
def lastUnit (N : Nat) : Nat → Int := fun i => if i + 1 = N then 1 else 0

/-- The N-th order scalar recursion, with zero initial conditions y(0) = … = y(N − 1) = 0 … computed as the
    first component of the companion state recursion. -/
def scalarRec (N : Nat) (a : Nat → Int) (u : Nat → Int) (n : Nat) : Int :=
  run (linStep N (companion N a) (lastUnit N)) (fun _ => 0) u n 0

/-- Shift structure of the companion state: component i + 1 at time n is component i at time n + 1. -/
theorem companion_shift (N : Nat) (a : Nat → Int) (x : Nat → Int) (u : Int) (i : Nat) (hi : i + 1 < N) :
    linStep N (companion N a) (lastUnit N) x u i = x (i + 1) := by
  simp only [linStep, matVec, companion, hi, if_true, lastUnit]
  rw [sumTo_single N (i + 1) _ (fun j _ hj => by simp [hj])]
  simp [hi, show i + 1 ≠ N by omega]

/-- The last companion component carries the recursion. -/
theorem companion_step (N : Nat) (hN : 0 < N) (a : Nat → Int) (x : Nat → Int) (u : Int) :
    linStep N (companion N a) (lastUnit N) x u (N - 1) = sumTo N (fun j => a j * x j) + u := by
  simp only [linStep, matVec, companion, lastUnit, show N - 1 + 1 = N by omega, Nat.lt_irrefl, if_false,
    if_true, Int.one_mul]

/-- The companion state at time n is (y(n), y(n + 1), …, y(n + N − 1)). -/
theorem companion_state (N : Nat) (a : Nat → Int) (u : Nat → Int) (n i : Nat) (hi : i < N) :
    run (linStep N (companion N a) (lastUnit N)) (fun _ => 0) u n i = scalarRec N a u (n + i) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    have := ih (n + 1) (by omega)
    rw [show n + 1 + i = n + (i + 1) by omega] at this
    rw [← this, run, companion_shift N a _ _ i hi]

/-- **The recursion of order N**: y(n + N) = Σ_{i<N} a_i·y(n + i) + u(n), for every n. -/
theorem scalarRec_eq (N : Nat) (hN : 0 < N) (a : Nat → Int) (u : Nat → Int) (n : Nat) :
    scalarRec N a u (n + N) = sumTo N (fun i => a i * scalarRec N a u (n + i)) + u n := by
  have h := companion_state N a u (n + 1) (N - 1) (by omega)
  rw [show n + 1 + (N - 1) = n + N by omega] at h
  rw [← h, run, companion_step N hN]
  congr 1
  apply sumTo_congr; intro i hi
  rw [companion_state N a u n i hi]

/-- **L-parallel look-ahead for every N-th order scalar recursion and every L**: the block loop
    X(k + 1) = C^L·X(k) + Σ_r C^{L−1−r}·e·u(Lk + r) (C the companion matrix) holds the outputs
    y(Lk), …, y(Lk + N − 1) (the book's "loop update" outputs, Fig. 10.18), for every block k. -/
theorem blockScalar_correct (N : Nat) (a : Nat → Int) (L : Nat) (u : Nat → Int) (k i : Nat) (hi : i < N) :
    blockLinState N (companion N a) (lastUnit N) L (fun _ => 0) (toBlocks L u) k i = scalarRec N a u (L * k + i) := by
  rw [blockLin_correct N _ _ L _ u k i hi, companion_state N a u _ i hi]

/-- N = 1 recovers the first-order look-ahead: the companion matrix of y(n + 1) = a·y(n) + u(n) is (a). -/
theorem scalarRec_one (a : Int) (u : Nat → Int) (n : Nat) : scalarRec 1 (fun _ => a) u n = iir1 a u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := scalarRec_eq 1 (by decide) (fun _ => a) u n
    simp only [sumTo, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      Nat.add_zero] at this
    rw [this, ih, iir1]

end LookAhead
end DSP
