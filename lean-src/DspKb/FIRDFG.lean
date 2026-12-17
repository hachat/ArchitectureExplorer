/-
  Part 7: algorithms vs. representations, and convolution as a data-flow graph.

  An ALGORITHM is what is computed: a map from input signals to output signals (`System Int`),
  e.g. convolution y = h ∗ x (§1.2.1). A REPRESENTATION is a graph that computes it: block diagram,
  SFG or DFG (§1.4, printed p. 33: "graphical representations … can bridge the gap between
  algorithmic descriptions and structural implementations"). One algorithm has many representations
  (p. 34: "various block diagrams can be derived for the same system"; p. 37: "various DFGs derived
  for one algorithm").

  Here a DFG gets an executable semantics: each node is an operation (input, addition, or
  multiplication by a constant) applied to its incoming edges, each edge delaying its data by w
  samples. Then the DFG of the direct-form FIR filter (Fig. 1.24(a), p. 38) is proved to compute the
  difference equation, so finite convolution is realized by a DFG as well as by an SFG.
-/
import DspKb.FIR
import DspKb.DFG

namespace DSP

/-- An algorithm: the input–output map of a DSP system. -/
abbrev Algorithm := System Int

/-- Operation of a DFG node. -/
inductive DFGOp where
  | inp              -- injects the input x(n)
  | add              -- sum of the incoming data
  | mul (c : Int)    -- c × (sum of the incoming data; one incoming edge in practice)
  deriving Repr

/-- A DFG with operations: the timing graph `dfg` (node times, edges with delays) plus what each node
    computes and which node is the output. -/
structure OpDFG where
  dfg    : DFG
  op     : Nat → DFGOp
  output : Nat

namespace OpDFG

/-- Data-driven evaluation (fuel-bounded, exact for acyclic DFGs with fuel = number of nodes):
    node v at iteration n applies its operation to the data on its incoming edges, an edge U → v with
    w delays bringing the value of U from iteration n − w (zero before time 0). -/
def eval (g : OpDFG) (x : Signal Int) : Nat → Nat → Signal Int
  | 0, _ => fun _ => 0
  | f + 1, v => fun n =>
      let s := (g.dfg.edges.map (fun e => if e.dst = v then delay e.delay (eval g x f e.src) n else 0)).sum
      match g.op v with
      | .inp => x n
      | .add => s
      | .mul c => c * s

/-- The algorithm computed by the DFG. -/
def response (g : OpDFG) (x : Signal Int) : Signal Int := g.eval x (g.dfg.numNodes + 1) g.output

end OpDFG

/-- A representation realizes an algorithm when it computes it for every input. -/
def SFG.Realizes (g : SFG Int) (A : Algorithm) : Prop := ∀ x, g.response x = A x
def OpDFG.Realizes (g : OpDFG) (A : Algorithm) : Prop := ∀ x, g.response x = A x

/-- DFG of the direct-form M-tap FIR filter, Fig. 1.24(a). Nodes: 0 = input x; 1 + k = multiplier
    b(k) (T_M u.t.); 1 + M + k = adder A_k (T_A u.t.); output = A_{M−1}. Edges: x → m_k with k delays
    (the delay line as edge delays), m_k → A_k, A_{k−1} → A_k without delay. -/
def firDFG (b : List Int) (tM tA : Nat := 2) : OpDFG :=
  let M := b.length
  { dfg := { numNodes := 2 * M + 1,
             time := fun v => if v = 0 then 0 else if v ≤ M then tM else tA,
             edges := (List.range M).map (fun k => ({ src := 0, dst := 1 + k, delay := k } : DFGEdge))
                      ++ (List.range M).map (fun k => ({ src := 1 + k, dst := 1 + M + k, delay := 0 } : DFGEdge))
                      ++ (List.range (M - 1)).map (fun i => ({ src := 1 + M + i, dst := 1 + M + i + 1, delay := 0 } : DFGEdge)) },
    op := fun v => if v = 0 then .inp else if v ≤ M then .mul (coeffs b (v - 1)) else .add,
    output := 2 * M }

theorem firDFG_sum (b : List Int) (tM tA : Nat) (F : DFGEdge → Int) :
    ((firDFG b tM tA).dfg.edges.map F).sum =
      sumTo b.length (fun k => F ⟨0, 1 + k, k⟩)
      + sumTo b.length (fun k => F ⟨1 + k, 1 + b.length + k, 0⟩)
      + sumTo (b.length - 1) (fun i => F ⟨1 + b.length + i, 1 + b.length + i + 1, 0⟩) := by
  simp [firDFG, List.map_append, List.sum_append, List.map_map, Function.comp_def, sum_range_map]
  omega

theorem firDFG_eval_succ (b : List Int) (tM tA : Nat) (x : Signal Int) (f v n : Nat) :
    (firDFG b tM tA).eval x (f + 1) v n =
      match (firDFG b tM tA).op v with
      | .inp => x n
      | .add => ((firDFG b tM tA).dfg.edges.map (fun e => if e.dst = v then delay e.delay ((firDFG b tM tA).eval x f e.src) n else 0)).sum
      | .mul c => c * ((firDFG b tM tA).dfg.edges.map (fun e => if e.dst = v then delay e.delay ((firDFG b tM tA).eval x f e.src) n else 0)).sum := by
  simp only [OpDFG.eval]

/-- Multiplier node m_k carries b(k)·x(n − k). -/
theorem firDFG_mul (b : List Int) (tM tA : Nat) (x : Signal Int) (k : Nat) (hk : k < b.length) (f n : Nat) :
    (firDFG b tM tA).eval x (f + 2) (1 + k) n = coeffs b k * delay k x n := by
  rw [firDFG_eval_succ]
  have hop : (firDFG b tM tA).op (1 + k) = .mul (coeffs b k) := by
    simp [firDFG, show 1 + k ≤ b.length by omega, show 1 + k - 1 = k by omega]
  rw [hop]; simp only []
  rw [firDFG_sum, sumTo_single _ k _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
  have hin : ∀ m, (firDFG b tM tA).eval x (f + 1) 0 m = x m := by
    intro m; simp [OpDFG.eval, firDFG]
  have hx : (firDFG b tM tA).eval x (f + 1) 0 = x := funext hin
  simp [hk, hx]

/-- Adder node A_k carries the partial sum Σ_{i ≤ k} b(i) x(n − i). -/
theorem firDFG_acc (b : List Int) (tM tA : Nat) (x : Signal Int) :
    ∀ k, k < b.length → ∀ f, k + 2 ≤ f → ∀ n,
      (firDFG b tM tA).eval x (f + 1) (1 + b.length + k) n = sumTo (k + 1) (fun i => coeffs b i * delay i x n) := by
  intro k
  have hop : ∀ j, (firDFG b tM tA).op (1 + b.length + j) = .add := by
    intro j; simp [firDFG, show ¬ 1 + b.length + j ≤ b.length by omega]
  induction k with
  | zero =>
    intro hk f hf n
    rw [firDFG_eval_succ, hop]; simp only []
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    rw [firDFG_sum, sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ 0 _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have hm : (firDFG b tM tA).eval x (f' + 2) (1 + 0) = fun n => coeffs b 0 * delay 0 x n :=
      funext (firDFG_mul b tM tA x 0 hk f')
    simp [hm, hk, sumTo]
  | succ k ih =>
    intro hk f hf n
    rw [firDFG_eval_succ, hop]; simp only []
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    rw [firDFG_sum, sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ (k + 1) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ k _ (fun i hi hik => if_neg (by first | omega | simp <;> omega))]
    have hm : (firDFG b tM tA).eval x (f' + 2) (1 + (k + 1)) = fun n => coeffs b (k + 1) * delay (k + 1) x n :=
      funext (firDFG_mul b tM tA x (k + 1) hk f')
    have ha : (firDFG b tM tA).eval x (f' + 2) (1 + b.length + k) = fun n => sumTo (k + 1) (fun i => coeffs b i * delay i x n) :=
      funext (ih (by omega) (f' + 1) (by omega))
    rw [sumTo_succ (k + 1)]
    simp [hm, ha, hk, show k < b.length - 1 by omega, show 1 + b.length + k + 1 = 1 + b.length + (k + 1) by omega]
    omega

/-- The DFG of Fig. 1.24(a) computes the FIR difference equation, for every M ≥ 1 and every input. -/
theorem firDFG_correct (b : List Int) (tM tA : Nat) (hM : 0 < b.length) (x : Signal Int) :
    (firDFG b tM tA).response x = firSpec b x := by
  funext n
  have h := firDFG_acc b tM tA x (b.length - 1) (by omega) (2 * b.length + 1) (by omega) n
  rw [show 1 + b.length + (b.length - 1) = 2 * b.length by omega, show b.length - 1 + 1 = b.length by omega] at h
  simp only [OpDFG.response, firSpec]
  rw [show (firDFG b tM tA).dfg.numNodes + 1 = 2 * b.length + 1 + 1 from rfl, show (firDFG b tM tA).output = 2 * b.length from rfl]
  exact h

/-- **Convolution is realized by a DFG** (finite-duration h): the DFG of Fig. 1.24(a) with taps h(0)…h(M). -/
theorem conv_realizable_by_DFG (h : Signal Int) (M : Nat) (hfin : FiniteDuration h M) :
    ∃ g : OpDFG, g.Realizes (conv h) := by
  have hfin' : FiniteDuration h (M + 1) := fun k hk => hfin k (by omega)
  refine ⟨firDFG ((List.range (M + 1)).map h), fun x => ?_⟩
  rw [firDFG_correct _ 2 2 (by simp), firSpec_eq_conv, coeffs_range_map h (M + 1) hfin']

/-- One algorithm, two representations: the direct-form SFG (Fig. 1.22(a)) and the DFG (Fig. 1.24(a))
    realize the same algorithm, convolution with b. -/
theorem fir_sfg_dfg_same_algorithm (b : List Int) (hM : 0 < b.length) :
    (firDirectSFG b).Realizes (conv (coeffs b)) ∧ (firDFG b).Realizes (conv (coeffs b)) := by
  constructor <;> intro x
  · rw [firDirectSFG_correct b hM, firSpec_eq_conv]
  · rw [firDFG_correct b 2 2 hM, firSpec_eq_conv]

example : ((firDFG [1, 2, 3]).response impulse).take 5 = [1, 2, 3, 0, 0] := by native_decide

end DSP
