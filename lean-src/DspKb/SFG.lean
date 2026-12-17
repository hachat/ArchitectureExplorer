/-
  Part 2: signal-flow graphs (SFG), Parhi §1.4.2.
  An SFG is a set of nodes and directed branches. A node represents a signal:
  a source node injects the input, every other node is the sum of its incoming branches.
  A branch `j → k` carries a linear transmittance; for DSP hardware it is a gain `c`
  followed by `d` unit delays, i.e. the transmittance `c · z⁻ᵈ`.
-/
import DspKb.Signal

namespace DSP

/-- A branch `src → dst` with transmittance `gain · z^(-delay)`. -/
structure Branch (α : Type) where
  src   : Nat
  dst   : Nat
  gain  : α
  delay : Nat
  deriving Repr

/-- A single-input single-output signal-flow graph. Nodes are `0 … numNodes-1`. -/
structure SFG (α : Type) where
  numNodes : Nat
  input    : Nat
  output   : Nat
  branches : List (Branch α)
  deriving Repr

set_option linter.unusedSectionVars false

namespace SFG

variable {α : Type} [Add α] [Mul α] [Zero α]

/-- Signal at node `k`, unfolding at most `fuel` branches backwards from `k`.
    For an acyclic SFG (every FIR SFG) `fuel = numNodes` is exact: a path visits each node at most once.
    The input node carries the input signal; any other node is the sum over its incoming branches
    `b` of `b.gain · (z^(-b.delay) v_{b.src})(n)`. -/
def nodeSignal (g : SFG α) (x : Signal α) : Nat → Nat → Signal α
  | 0, _ => fun _ => 0
  | fuel + 1, k => fun n =>
      if k = g.input then x n
      else ((g.branches.filter (·.dst == k)).map
              (fun b => b.gain * delay b.delay (nodeSignal g x fuel b.src) n)).sum

/-- Input–output behaviour of the SFG: the signal at the output node. -/
def response (g : SFG α) (x : Signal α) : Signal α :=
  g.nodeSignal x g.numNodes g.output

/-- Structural sanity check: every branch endpoint is a node, and the input node has no incoming branch. -/
def WellFormed (g : SFG α) : Prop :=
  g.input < g.numNodes ∧ g.output < g.numNodes ∧
  ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes ∧ b.dst ≠ g.input

/-- Flow-graph reversal (transposition), Parhi §1.4.2: reverse every branch and exchange the
    input and output nodes, keeping each branch's gain and delay. For a single-input single-output
    linear SFG the transposed graph has the same transfer function. -/
def transpose (g : SFG α) : SFG α :=
  { numNodes := g.numNodes, input := g.output, output := g.input,
    branches := g.branches.map fun b => { b with src := b.dst, dst := b.src } }

/-- Transposing twice gives back the original graph. -/
theorem transpose_transpose (g : SFG α) : g.transpose.transpose = g := by
  cases g with
  | mk n i o bs =>
    simp only [transpose, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id bs]
    apply List.map_congr_left
    intro b _
    rfl

/-- Number of delay elements (z⁻¹) in the SFG: the register count of a direct mapping to hardware. -/
def delayCount (g : SFG α) : Nat := (g.branches.map (·.delay)).sum

/-- Number of non-trivial gains (multipliers), given a predicate for "gain is 1". -/
def multiplierCount (g : SFG α) (isOne : α → Bool) : Nat :=
  (g.branches.filter (fun b => !isOne b.gain)).length

/-- Number of branches entering node `k`. -/
def inDegree (g : SFG α) (k : Nat) : Nat := (g.branches.filter (·.dst == k)).length

/-- Number of two-input adders: a node with `k` incoming branches sums them with `k − 1` adders
    (Parhi §1.4.2: an adder is a node with several incoming edges; multipliers are not nodes but branch
    gains, "constant gain multipliers", p. 35). -/
def adderCount (g : SFG α) : Nat := ((List.range g.numNodes).map (fun k => g.inDegree k - 1)).sum

/-- Transposition keeps the number of registers. -/
theorem delayCount_transpose (g : SFG α) : g.transpose.delayCount = g.delayCount := by
  simp [delayCount, transpose, List.map_map, Function.comp_def]

/-- Transposition keeps the number of multipliers. -/
theorem multiplierCount_transpose (g : SFG α) (isOne : α → Bool) :
    g.transpose.multiplierCount isOne = g.multiplierCount isOne := by
  simp [multiplierCount, transpose, List.filter_map, Function.comp_def]

end SFG
end DSP
