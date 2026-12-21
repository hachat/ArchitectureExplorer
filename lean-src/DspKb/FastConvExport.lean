/-
  Export of the fast-convolution and systolic normal forms (`lake exe dspkb-rules fastconv`), rendered from the Lean
  values in FastConv.lean, Systolic.lean and Dependence.lean. Nothing here proves anything: every instance below is
  checked by a theorem there (named in its "lean" field); the export recomputes the same Boolean checks
  (`FC.check`, `Mapping3.Feasible`, …) so that a drift between the file and the proofs is visible.
  app/fastconv.py and app/dependence.py are tested against this file (tests/test_fastconv.py).
-/
import Lean.Data.Json
import DspKb.FastConv
import DspKb.Systolic

open Lean (Json)
namespace DSP
namespace FastConvExport
open FastConv

def rat (q : Rat) : Json := Json.str (toString q)
def ratRow (n : Nat) (f : Nat → Rat) : Json := Json.arr ((List.range n).map (fun j => rat (f j))).toArray
def mat (r c : Nat) (f : Nat → Nat → Rat) : Json := Json.arr ((List.range r).map (fun i => ratRow c (f i))).toArray

/-- An algorithm in bilinear normal form s = C·diag(A h)·(D x). -/
def fcJson (id name kind book lean : String) (F : FC) (τ : Nat → Nat → Nat → Rat) : Json :=
  Json.mkObj [("id", Json.str id), ("name", Json.str name), ("target", Json.str kind), ("book", Json.str book),
    ("lean", Json.str lean), ("N", Json.num F.N), ("L", Json.num F.L), ("n", Json.num F.n), ("mults", Json.num F.m),
    ("A", mat F.m F.N F.A), ("D", mat F.m F.L F.D), ("C", mat F.n F.m F.C), ("check", Json.bool (F.check τ))]

def pts (l : List Rat) : Nat → Rat := fun i => l.getD i 0

/-- The general constructions, instantiated at sample point sets (Python must reproduce them exactly). -/
def constructions : List Json :=
  let ct := fun (N L : Nat) (l : List Rat) =>
    Json.mkObj [("method", Json.str "cook_toom"), ("N", Json.num N), ("L", Json.num L), ("points", Json.arr (l.map rat).toArray),
      ("lean", Json.str "FastConv.cookToom_valid"),
      ("algorithm", fcJson s!"cookToom {N} {L}" "Cook–Toom" "linear" "§8.2, Algorithm 8.2.1, p. 229 [244]" "FastConv.cookToom" (cookToom N L (pts l)) linT),
      ("distinct", Json.bool (distinctB (N + L - 1) (pts l)))]
  let mct := fun (N L : Nat) (l : List Rat) =>
    Json.mkObj [("method", Json.str "modified_cook_toom"), ("N", Json.num N), ("L", Json.num L), ("points", Json.arr (l.map rat).toArray),
      ("lean", Json.str "FastConv.modCookToom_valid"),
      ("algorithm", fcJson s!"modCookToom {N} {L}" "modified Cook–Toom" "linear" "§8.2, Algorithm 8.2.2, p. 234 [249]" "FastConv.modCookToom" (modCookToom N L (pts l)) linT),
      ("distinct", Json.bool (distinctB (N + L - 2) (pts l)))]
  [ct 2 2 [0, 1, -1], ct 2 3 [0, 1, -1, 2], ct 3 3 [0, 1, -1, 2, -2], ct 3 2 [0, 1, -1, 1/2],
   mct 2 2 [0, -1], mct 2 3 [0, 1, -1], mct 3 3 [0, 1, -1, 2], mct 4 2 [0, 1, -1, 2]]

def instances : List Json :=
  [fcJson "complex" "(8.2) complex multiplication with 3 real multiplications" "negacyclic" "§8.1, (8.2), p. 228 [243]" "FastConv.complexMul_valid" complexMul negT,
   fcJson "ex821" "Example 8.2.1: 2 × 2 Cook–Toom, β = 0, 1, −1" "linear" "Example 8.2.1, (8.11), p. 231 [246]" "FastConv.ex821_valid" ex821 linT,
   fcJson "ex822" "Example 8.2.2: 2 × 3 Cook–Toom, β = 0, 1, −1, 2" "linear" "Example 8.2.2, (8.16), p. 233 [248]" "FastConv.ex822_valid" ex822 linT,
   fcJson "ex823" "Example 8.2.3: 2 × 2 modified Cook–Toom, β = 0, −1" "linear" "Example 8.2.3, (8.28), p. 235 [250]" "FastConv.ex823_valid" ex823 linT,
   fcJson "ex824" "Example 8.2.4: 2 × 3 modified Cook–Toom, β = 0, 1, −1" "linear" "Example 8.2.4, (8.33), p. 237 [252]" "FastConv.ex824_valid" ex824 linT,
   fcJson "ex833" "Example 8.3.3: 2 × 3 Winograd, m = p(p − 1)(p² + 1)" "linear" "Example 8.3.3, p. 240 [255]" "FastConv.ex833_valid" ex833 linT,
   fcJson "ex834" "Example 8.3.4: 2 × 3 modified Winograd, m = p(p − 1)(p + 1)" "linear" "Example 8.3.4, (8.61), p. 244 [259]" "FastConv.ex834_valid" ex834 linT,
   fcJson "ex841" "Example 8.4.1: 4 × 4 iterated from 2 × 2 modified Cook–Toom (9 mults)" "linear" "Example 8.4.1, p. 245 [260]" "FastConv.ex841_valid" ex841 linT,
   fcJson "ex851" "Example 8.5.1: 4-point cyclic convolution, m = (p − 1)(p + 1)(p² + 1)" "cyclic" "Example 8.5.1, (8.74), p. 248 [263]" "FastConv.ex851_valid" ex851 (cycT 4),
   fcJson "ex852" "Example 8.5.2: 3 × 3 linear convolution from 4-point cyclic" "linear" "Example 8.5.2, (8.79), p. 250 [265]" "FastConv.ex852_valid" ex852 linT,
   fcJson "ex861" "Example 8.6.1: 3 × 3 linear convolution by inspection" "linear" "Example 8.6.1, (8.82), p. 251 [266]" "FastConv.ex861_valid" ex861 linT]

def poly (f : RPoly) (d : Nat) : Json := ratRow d f.c

/-- CRT tables of the Winograd examples: moduli mᵢ, Nᵢ, nᵢ with Nᵢ·Mᵢ + nᵢ·mᵢ = 1 (coefficients, constant first). -/
def crtTable (id lean : String) (m Ni ni : Nat → RPoly) (K : Nat) : Json :=
  Json.mkObj [("id", Json.str id), ("lean", Json.str lean),
    ("moduli", Json.arr ((List.range K).map (fun i => poly (m i) 4)).toArray),
    ("N", Json.arr ((List.range K).map (fun i => poly (Ni i) 4)).toArray),
    ("n", Json.arr ((List.range K).map (fun i => poly (ni i) 4)).toArray),
    ("M", poly (RPoly.pprod K m) 6)]

def crtTables : List Json :=
  [crtTable "ex833" "FastConv.RPoly.ex833_bezout" RPoly.ex833m RPoly.ex833N RPoly.ex833n 3,
   crtTable "ex834" "FastConv.RPoly.ex834_bezout" RPoly.ex834m RPoly.ex834N RPoly.ex834n 3,
   crtTable "ex851" "FastConv.RPoly.ex851_bezout" RPoly.ex851m RPoly.ex851N RPoly.ex851n 3]

def iJ (z : Int) : Json := Json.num z
def idx3 (v : DG.Idx3) : Json := Json.arr #[iJ v.1, iJ v.2.1, iJ v.2.2]
def idx2 (v : DG.Idx) : Json := Json.arr #[iJ v.1, iJ v.2]

def solJson (id note : String) (m : DG.Mapping3) : Json :=
  Json.mkObj [("id", Json.str id), ("note", Json.str note), ("d", idx3 m.d), ("P", Json.arr #[idx3 m.P1, idx3 m.P2]), ("s", idx3 m.s),
    ("feasible", Json.bool (decide m.Feasible)), ("Ptd", Json.arr #[iJ (DG.dot3 m.P1 m.d), iJ (DG.dot3 m.P2 m.d)]),
    ("std", iJ (DG.dot3 m.s m.d)), ("hue_den", Json.num m.hueDen),
    ("edges", Json.arr ([((0 : Int), (1 : Int), (0 : Int)), (1, 0, 0), (0, 0, 1)].map (fun e =>
       let r := m.edgeMap e; Json.arr #[idx2 r.1, iJ r.2])).toArray)]

def matmul : Json := Json.mkObj [
  ("lean", Json.str "DG.matArray_correct"), ("book", Json.str "§7.5, p. 205–210 [220–225]"),
  ("edges", Json.str "a = (0,1,0), b = (1,0,0), c = (0,0,1)"),
  ("solutions", Json.arr #[solJson "sol1" "Solution 1" DG.sol1, solJson "sol2" "Solution 2, Pᵀ row 2 corrected to (0 1 1)" DG.sol2,
     solJson "sol3" "Solution 3" DG.sol3, solJson "sol4" "Solution 4" DG.sol4, solJson "sol5" "Solution 5" DG.sol5,
     solJson "sol6" "Solution 6" DG.sol6, solJson "sol2_printed" "Solution 2 as printed (p. 208)" DG.sol2Printed,
     solJson "sol7_printed" "Solution 7 as printed (p. 210)" DG.sol7Printed])]

def delays : Json := Json.mkObj [
  ("lean", Json.str "DG.delaySched_iff"), ("book", Json.str "§7.6, Example 7.6.1, (7.24), Table 7.10, p. 210–212 [225–227]"),
  ("d", idx2 (0, 1)), ("p", idx2 (1, 0)), ("s", idx2 (1, 1)), ("N1", Json.num 4),
  ("edges", Json.arr (([("a", ((0 : Int), (1 : Int)), 0), ("b", (1, 0), 0), ("c", (-1, -1), 4)] : List (String × DG.Idx × Nat)).map
     (fun (nm, e, w) => Json.mkObj [("id", Json.str nm), ("e", idx2 e), ("w", Json.num w),
        ("pe", iJ (DG.dot (1, 0) e)), ("link", iJ (DG.delayLink (1, 1) (0, 1) e w 4))])).toArray)]

def fastconvJson : Json := Json.mkObj [
  ("schema", Json.str "dspkb-fastconv/1"),
  ("normal_form", Json.str "s = C · diag(A h) · (D x): A is mults × N, D is mults × L, C is n × mults; valid iff Σᵢ C[k][i]·A[i][a]·D[i][b] = τ(k, a, b)"),
  ("targets", Json.mkObj [("linear", Json.str "τ = [a + b = k], n = N + L − 1"), ("cyclic", Json.str "τ = [a + b ≡ k (mod n)]"),
     ("negacyclic", Json.str "τ = [a + b = k] − [a + b = k + n], product mod pⁿ + 1")]),
  ("theorems", Json.arr #[Json.str "FastConv.FC.eval_correct", Json.str "FastConv.cookToom_valid", Json.str "FastConv.modCookToom_valid",
     Json.str "FastConv.RPoly.crt_poly", Json.str "FastConv.RPoly.winograd_correct", Json.str "FastConv.RPoly.modWinograd_correct", Json.str "FastConv.nest_valid"]),
  ("instances", Json.arr instances.toArray), ("constructions", Json.arr constructions.toArray), ("crt", Json.arr crtTables.toArray),
  ("systolic", Json.mkObj [("matmul", matmul), ("delays", delays)])]

end FastConvExport
end DSP
