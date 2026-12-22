/-
  Export of the DCT architectures (`lake exe dspkb-rules dct`) as signal-flow graphs.

  The graphs are rendered from the same definitions the theorems of DCTArch.lean are about (`DCT.directOf`, `evenOddOf`,
  `fig914With`, `fastOf`), instantiated with symbolic gains ("c3" = cos(3π/2N)) instead of ring elements. Nothing here
  proves anything: app/dct.py recomputes the transfer matrix of every exported graph exactly (ℚ[x]/(x^{2N} + 1)) and
  compares it with (9.46); tests/test_dct.py does so for all of them and compares the costs with `Arch.mults`, `Arch.adds`.
-/
import Lean.Data.Json
import DspKb.DCTArch

open Lean (Json)
namespace DSP
namespace DCTExport
open Arch

/-- A symbolic gain. -/
structure Sym where
  s : String

instance : Neg Sym := ⟨fun a => ⟨if a.s.startsWith "−" then (a.s.drop 1).toString else "−" ++ a.s⟩⟩
instance : Add Sym := ⟨fun a b => ⟨s!"({a.s} + {b.s})"⟩⟩
instance : Sub Sym := ⟨fun a b => ⟨s!"({a.s} − {b.s})"⟩⟩

/-- cos(iπ/2N) reduced to the first quadrant (`CosSeq.even`, `half`, `period`). -/
def symC (N : Nat) (i : Int) : Sym :=
  let m := (i % (4 * N : Int)).toNat
  if m ≤ N then ⟨s!"c{m}"⟩ else if m ≤ 2 * N then ⟨s!"−c{2 * N - m}"⟩
  else if m ≤ 3 * N then ⟨s!"−c{m - 2 * N}"⟩ else ⟨s!"c{4 * N - m}"⟩

def symSec (i : Nat) : Sym := ⟨s!"1/(2c{i})"⟩

structure Node where
  id : String
  op : String := ""
  stage : Nat
  lane : Nat

structure Edge where
  src : String
  dst : String
  g : Coef Sym

structure G where
  nodes : Array Node := #[]
  edges : Array Edge := #[]

/-- Lanes an architecture needs, inner stages included (so that blocks side by side never share a lane). -/
def width : Arch Sym → Nat
  | .mat m n _ => max m n | .box m n _ _ _ => max m n | .seq a b => max (width a) (width b) | .par a b => width a + width b

/-- Add the nodes and branches of an architecture. `lanes`: the node that carries each input; the result carries the outputs.
    A row with one unit gain is a wire; any other row is a node with one branch per nonzero coefficient. -/
def build : Arch Sym → Nat → Nat → Array String → G → G × Array String × Nat
  | .mat m n M, st, off, lanes, g0 => Id.run do
    let mut g := g0
    let mut out : Array String := #[]
    for i in List.range m do
      let js := (List.range n).filter (fun j => (M i j).isEdge == 1)
      match js, js.map (M i) with
      | [j], [.one] => out := out.push (lanes.getD j "?")
      | _, _ =>
        let id := s!"n{st}_{off + i}"
        g := { g with nodes := g.nodes.push { id := id, stage := st, lane := off + i } }
        for j in js do g := { g with edges := g.edges.push ⟨lanes.getD j "?", id, M i j⟩ }
        out := out.push id
    return (g, out, st + 1)
  | .box _ _ _ _ _, st, _, lanes, g => (g, lanes, st)
  | .seq a b, st, off, lanes, g => let (g1, l1, s1) := build a st off lanes g; build b s1 off l1 g1
  | .par a b, st, off, lanes, g =>
    let (g1, l1, s1) := build a st off (lanes.extract 0 a.nin) g
    let (g2, l2, s2) := build b st (off + width a) (lanes.extract a.nin lanes.size) g1
    (g2, l1 ++ l2, max s1 s2)

def isOne : Coef Sym → Bool | .one => true | _ => false

/-- Remove inner nodes with one incoming and one outgoing branch when one of the two gains is 1 (series branches). -/
def simplify (g : G) : G := Id.run do
  let mut es := g.edges
  let mut ns : Array Node := #[]
  for v in g.nodes do
    let i := es.filter (fun e => e.dst == v.id)
    let o := es.filter (fun e => e.src == v.id)
    if v.op == "" && i.size == 1 && o.size == 1 then
      let e := i.getD 0 ⟨"", "", .one⟩
      let f := o.getD 0 ⟨"", "", .one⟩
      if isOne e.g || isOne f.g then
        es := (es.filter (fun x => x.src != v.id)).map (fun x => if x.dst == v.id then ⟨x.src, f.dst, if isOne f.g then e.g else f.g⟩ else x)
        continue
    ns := ns.push v
  return ⟨ns, es⟩

def graph (a : Arch Sym) (xin xout name : String) : Json := Id.run do
  let ins := (List.range a.nin).map (fun i => s!"{xin}{i}")
  let (g, outs, st) := build a 1 0 ins.toArray {}
  let mut g := g
  for i in List.range a.nout do
    g := { g with nodes := g.nodes.push { id := s!"{xout}{i}", op := "output", stage := st, lane := i },
                  edges := g.edges.push ⟨outs.getD i "?", s!"{xout}{i}", .one⟩ }
  g := simplify g
  -- columns without nodes are dropped
  let used := (List.range (st + 1)).filter (fun k => k == 0 || g.nodes.any (fun n => n.stage == k))
  let col := fun k => (used.idxOf k)
  let node := fun (n : Node) => Json.mkObj ([("id", Json.str n.id)] ++ (if n.op == "" then [] else [("op", Json.str n.op)]) ++
    [("stage", Json.num (col n.stage)), ("lane", Json.num n.lane)])
  let edge := fun (e : Edge) => Json.mkObj [("from", Json.str e.src), ("to", Json.str e.dst), ("delay", Json.num 0),
    ("gain", match e.g with | .one => Json.num 1 | .neg => Json.num (-1 : Int) | .zero => Json.num 0 | .mul c => Json.str c.s),
    ("multiplier", Json.bool (e.g.isMul == 1))]
  let inputs := (List.range a.nin).map (fun i => node { id := s!"{xin}{i}", op := "input", stage := 0, lane := i })
  return Json.mkObj [("kind", Json.str "sfg"), ("name", Json.str name), ("nodes", Json.arr (inputs.toArray ++ g.nodes.map node)),
    ("edges", Json.arr (g.edges.map edge))]

/-- The DCT and its transposed graph, which computes (N/2)·x(n) from the X(k) (`DCT.idct_of_dct`). -/
def entry (m : Nat) (id name formula book : String) (lean : List String) (a : Arch Sym) : Json :=
  let N : Nat := 2 ^ m
  Json.mkObj [("N", Json.num N), ("structure", Json.str id), ("name", Json.str name), ("formula", Json.str formula), ("book", Json.str book),
    ("lean", Json.arr (lean.map Json.str).toArray), ("mults", Json.num a.mults), ("adds", Json.num a.adds),
    ("mults_transposed", Json.num a.transpose.mults), ("adds_transposed", Json.num a.transpose.adds),
    ("dct", graph a "x" "X" s!"{N}-point DCT, {name}"), ("idct", graph a.transpose "X" "x" s!"{N}-point inverse DCT, {name} (transposed)")]

def entries : List Json := (([1, 2, 3, 4] : List Nat).map (fun m =>
  let N : Nat := 2 ^ m
  let c := symC N
  let r := c (N / 2 : Nat)
  [entry m "direct" "direct form" "N(N − 1) + 1" "(9.46), p. 277 [291]" ["DCT.direct_correct", "DCT.direct_cost"] (DCT.directOf N c r),
   entry m "evenodd" "even–odd decomposition" "(N² + 2)/3" "Fig. 9.10, 9.12, p. 278–280 [292–294]" ["DCT.evenOdd_correct", "DCT.evenOdd_cost"] (DCT.evenOddOf m c r)] ++
  (if m = 3 then
    [entry m "rotators" "rotator form (4-multiplier rotators)" "16 (N = 8)" "Fig. 9.12 with Fig. 9.13(b)–(d), p. 279–281 [293–295]" ["DCT.fig914With_rot", "DCT.fig914_cost"] (DCT.fig914With rot c),
     entry m "fig914" "rotator form (3-multiplier rotators)" "13 (N = 8)" "Fig. 9.14, p. 282 [296]" ["DCT.fig914_correct", "DCT.fig914_derives", "DCT.fig914_cost"] (DCT.fig914With rot3 c)]
   else []) ++
  [entry m "fast" "fast DCT (decimation in frequency)" "(N/2)·log₂N + 1" "§9.3.2, (9.56)–(9.66), Fig. 9.16, 9.17, p. 281–286 [295–300]" ["DCT.fast_correct", "DCT.fast_cost"] (DCT.fastOf m c symSec r)])).flatten

def dctJson : Json := Json.mkObj [
  ("generated_by", Json.str "lake exe dspkb-rules dct (from DCT.directOf, evenOddOf, fig914With, fastOf)"),
  ("gains", Json.str "c<i> = cos(iπ/2N); e(0) = 1/√2 = c<N/2>"),
  ("note", Json.str "Inverse graphs are the transposed DCT graphs; they compute (N/2)·x(n), so (9.47) needs one more scaling by 2/N."),
  ("lean", Json.arr #[Json.str "DCT.orth", Json.str "DCT.idct_dct", Json.str "DCT.idct_of_dct"]),
  ("entries", Json.arr entries.toArray)]

end DCTExport
end DSP
