/-
  Part 6: data-flow graphs (DFG), Parhi §1.4.3 (printed p. 36–37, Fig. 1.23).

  "In data-flow graph (DFG) representations, the nodes represent computations (or functions or
  subtasks) and the directed edges represent data paths … and each edge has a nonnegative number of
  delays associated with it. … Associated with each node is its execution time" (p. 36).

  Data-driven property (p. 37): "any node can fire (perform its computation) whenever all the input
  data are available. This implies that a node with no input edges can fire at any time … a node
  with multiple input edges can only fire after all its precedent nodes have fired."

  Precedence constraints (p. 37): every edge U → V is a precedence constraint between U and V.
  It is intra-iteration if the edge has zero delays (iteration k of U before iteration k of V) and
  inter-iteration if it has one or more delays (with w delays, iteration k of U before iteration
  k + w of V).
-/
namespace DSP

/-- A DFG edge U → V carrying `delay` delays (a nonnegative integer, so `Nat`). -/
structure DFGEdge where
  src   : Nat
  dst   : Nat
  delay : Nat
  deriving Repr, DecidableEq

/-- A DFG: nodes `0 … numNodes − 1`, execution time of each node (u.t.), edges with delays. -/
structure DFG where
  numNodes : Nat
  time     : Nat → Nat
  edges    : List DFGEdge

namespace DFG

/-- Intra-iteration precedence constraint: the edge has no delay. -/
def IntraIteration (e : DFGEdge) : Prop := e.delay = 0
/-- Inter-iteration precedence constraint: the edge has one or more delays. -/
def InterIteration (e : DFGEdge) : Prop := 1 ≤ e.delay

instance (e : DFGEdge) : Decidable (IntraIteration e) := inferInstanceAs (Decidable (e.delay = 0))
instance (e : DFGEdge) : Decidable (InterIteration e) := inferInstanceAs (Decidable (1 ≤ e.delay))

/-- Every edge is exactly one of the two kinds of precedence constraint. -/
theorem intra_xor_inter (e : DFGEdge) : (IntraIteration e ∨ InterIteration e) ∧ ¬ (IntraIteration e ∧ InterIteration e) := by
  unfold IntraIteration InterIteration; omega

/-- Precedence constraint of edge `e`: iteration `i` of `e.src` must complete before iteration `k`
    of `e.dst`, where `k = i + e.delay`. -/
def Precedes (e : DFGEdge) (i k : Nat) : Prop := k = i + e.delay

/-- An intra-iteration edge orders the same iteration of its two nodes. -/
theorem intra_same_iteration (e : DFGEdge) (h : IntraIteration e) (i k : Nat) : Precedes e i k ↔ k = i := by
  unfold Precedes IntraIteration at *; omega

/-- An inter-iteration edge orders an earlier iteration of the source before a later one of the target. -/
theorem inter_earlier_iteration (e : DFGEdge) (h : InterIteration e) (i k : Nat) (hp : Precedes e i k) : i < k := by
  unfold Precedes InterIteration at *; omega

/-- Data-driven firing rule: node `v` can fire its iteration `k` when, for every incoming edge
    `U → v` with `w` delays and `w ≤ k`, iteration `k − w` of `U` has fired (`fired U i`). Inputs
    with `w > k` come from the initial state of the delays. -/
def Ready (g : DFG) (fired : Nat → Nat → Prop) (v k : Nat) : Prop :=
  ∀ e ∈ g.edges, e.dst = v → e.delay ≤ k → fired e.src (k - e.delay)

/-- "A node with no input edges can fire at any time" (p. 37). -/
theorem ready_of_no_inputs (g : DFG) (fired : Nat → Nat → Prop) (v k : Nat)
    (h : ∀ e ∈ g.edges, e.dst ≠ v) : g.Ready fired v k :=
  fun e he hv _ => absurd hv (h e he)

/-- "A node with multiple input edges can only fire after all its precedent nodes have fired" (p. 37):
    readiness gives each predecessor's required iteration. -/
theorem ready_needs_all_inputs (g : DFG) (fired : Nat → Nat → Prop) (v k : Nat) (hr : g.Ready fired v k)
    (e : DFGEdge) (he : e ∈ g.edges) (hv : e.dst = v) (hw : e.delay ≤ k) : fired e.src (k - e.delay) :=
  hr e he hv hw

/-- In iteration 0 only intra-iteration inputs are needed (all delayed inputs are initial state). -/
theorem ready_zero (g : DFG) (fired : Nat → Nat → Prop) (v : Nat)
    (h : ∀ e ∈ g.edges, e.dst = v → IntraIteration e → fired e.src 0) : g.Ready fired v 0 := by
  intro e he hv hw
  have : e.delay = 0 := by omega
  simpa [this] using h e he hv this

end DFG

/-- Fig. 1.23(b): y(n) = a·y(n−1) + x(n). Node 0 = A (adder, 2 u.t.), node 1 = B (multiplier, 4 u.t.).
    A → B carries one delay (inter-iteration), B → A none (intra-iteration). -/
def fig1_23 : DFG :=
  { numNodes := 2, time := fun v => if v = 0 then 2 else 4,
    edges := [⟨0, 1, 1⟩, ⟨1, 0, 0⟩] }

example : DFG.InterIteration ⟨0, 1, 1⟩ := by decide
example : DFG.IntraIteration ⟨1, 0, 0⟩ := by decide
/-- The iteration of Fig. 1.23(b) takes 2 + 4 = 6 u.t. (p. 36). -/
example : fig1_23.time 0 + fig1_23.time 1 = 6 := by decide

end DSP
