import ExactCVP.ReleaseZeroMarks
import ExactCVP.ReleaseTreeLaw
import ExactCVP.ReleaseMatrixDraw
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseForestArgs

/-! # One tree at the empty-child entry
The text has three useful return sites. The first exposes the peel, the
second also appends the roots, and the last reinstalls the tree arguments.
-/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

structure Args where
  d : ℕ
  r : ℕ
  j : ℕ
  u : ℕ
  p : ℕ
  B : ℕ
  old : ℕ
  base : ℕ
  left : ℕ

namespace Args
variable (a : Args)

abbrev n := 15*a.d+a.r
abbrev draw : MatrixDraw.Params := ⟨a.d,a.r,a.j,a.p⟩
abbrev Matrix := Maps (15*a.d) a.r
abbrev Tape := Front.Bits (Front.recordBits 0 (Front.groupBits a.j) a.j*a.u)
abbrev Label := a.Matrix × a.Tape
def stop := ZeroMarks.stop a.draw.next a.n a.u
abbrev batch (M : a.Matrix) : RouteBatch.Batch :=
  ⟨a.d,a.r,a.j,a.u,fun _ => 0,M,a.draw.next,a.draw.raw,a.stop,a.B⟩
abbrev source (x : a.Label) := (a.batch x.1).source x.2
def paths (t : a.Tape) := SplitPaths.paths (Front.groupBits a.j) a.j a.u t
noncomputable def roots (x : a.Label) : List (Vec a.n) := PeelRAM.answer (a.source x) a.B
noncomputable def next (x : a.Label) := PeelRAM.firstFree (a.source x) a.B

theorem marks (M : a.Matrix) : List.ofFn (a.batch M).X = ZeroMarks.zeros a.n a.u := by
  change List.ofFn (fun _ : Fin a.u => (0 : Vec a.n)) = List.replicate a.u 0
  exact List.ofFn_const _ _

theorem collect (x : a.Label) :
    a.roots x = SplitPaths.collect x.1 a.j a.B (ZeroMarks.zeros a.n a.u) (a.paths x.2) := by
  rw [← a.marks x.1]
  exact ((a.batch x.1).online_eq x.2).trans (TreeLaw.result_eq (a := a.batch x.1) x.2)

theorem signed (x : a.Label) :
    a.roots x = (PairStream.outputs (RouteKey.rowRules x.1 (Shear.order a.d a.r))
      (List.ofFn ((a.batch x.1).item x.2))).take a.B := (a.batch x.1).online_eq x.2

theorem cap (x : a.Label) : (a.roots x).length ≤ a.B := PeelRAM.answer_le ..

theorem raw_ge : a.p ≤ a.draw.raw := by
  change a.p ≤ a.p + a.draw.area + a.draw.cells + a.n
  omega

theorem draw_ge : a.p ≤ a.draw.next := a.raw_ge.trans (Nat.le_add_right ..)

theorem stop_ge : a.draw.next ≤ a.stop := Nat.le_add_right ..

theorem valid (hi : 265 ≤ a.p) (M : a.Matrix) : RouteBatch.Valid (a.batch M) := by
  have := a.raw_ge
  have := a.draw_ge
  have := a.stop_ge
  exact ⟨show 258 ≤ a.stop by omega,show 256 < a.draw.next by omega,
    show 256 < a.draw.raw by omega,le_rfl,a.stop_ge⟩

theorem source_ge (x : a.Label) : a.stop ≤ (a.source x).p := by
  change a.stop ≤ a.stop + (a.batch x.1).len + a.u + a.u
  omega

theorem next_ge (x : a.Label) : a.p ≤ a.next x := by
  have le : (a.source x).p ≤ (PeelRAM.bottom (a.source x)).p :=
    PeelRAM.descend_ptr _ _
  refine a.draw_ge.trans (a.stop_ge.trans ((a.source_ge x).trans (le.trans ?_)))
  rw [next,PeelRAM.firstFree,LayerInit.Source.root_cells]
  omega

theorem below (x : a.Label) : AppendRoots.Below (a.source x) a.p :=
  AppendRoots.Below.of_bases (a.draw_ge.trans (a.stop_ge.trans (a.source_ge x)))
    a.draw_ge a.raw_ge (a.draw_ge.trans (a.stop_ge.trans (Nat.le_add_right ..)))

theorem coeff (x : a.Label) : (a.source x).table.coeffBits = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact RouteKeysRAM.Table.coeffBits_le _ (fun _ _ => le_rfl)

end Args

/-- The selected branch. No descriptor, route, matrix or scratch assumptions. -/
structure Input (a : Args) (m : Memory) : Prop where
  dim : m 100 = a.d
  cols : m 101 = a.r
  level : m 102 = a.j
  count : m 103 = a.u
  free : m 113 = a.p
  quota : m 116 = a.B
  stored : m 117 = a.old
  ptr : m 118 = a.base
  remaining : m 119 = a.left
  empty : m 150 = 0
  high : 265 ≤ a.p
  clean : Clean a.p m

/-- Register 25 comes from the drawn matrix. It holds the physical stride. -/
def save : List Transfers.Link :=
  [(r[40],r[117]),(r[41],r[118]),(r[42],r[119]),(r[43],r[100]),(r[44],r[101]),
    (r[226],r[102]),(r[230],r[103])]
def args : List Transfers.Link := [(r[228],r[25]),(r[227],r[113])]
def install : List Transfers.Link :=
  [(r[100],r[43]),(r[101],r[44]),(r[102],r[226]),(r[103],r[230]),(r[104],r[227]),
    (r[113],r[219]),(r[117],r[40]),(r[118],r[41]),(r[119],r[42])]
def restart : List Transfers.Link := [(r[102],r[226]),(r[103],r[230]),(r[113],r[115])]
def move (xs : List Transfers.Link) : Text := block (Transfers.ops xs)
def start : Text := .seq (move save) MatrixDraw.text
/-- Register renaming of the six zero-mark operations. The stride
argument is 228 and the temporary rank is 229, keeping 240–255 intact. -/
def reserveOps : Ops :=
  [.const r[103] 1, .mul r[100] r[230] r[103], .mul r[102] r[227] r[103],
   .mul r[229] r[228] r[103], .mul r[101] r[100] r[229], .add r[219] r[102] r[101]]
def reserve : Text := block reserveOps
def registers : Finset ℕ := {100,101,102,103,229,219}

def bridge : Text := .seq (move args) (.seq reserve (move install))
def prepare : Text := .seq start bridge
def tree : Text := .seq prepare RouteBatch.online
def withAppend : Text := .seq tree AppendRoots.program
def program : Text := .seq withAppend (move restart)
def image (t : Text) (pc : ℕ) := fragment ctl (lowered t) pc
def code (pc : ℕ) := image program pc

theorem start_size : (lowered start).size = 116 := rfl
theorem bridge_size : (lowered bridge).size = 19 := rfl
theorem prepare_size : (lowered prepare).size = 135 := rfl
theorem tree_size : (lowered tree).size = 1167 := rfl
theorem append_size : (lowered withAppend).size = 1187 := rfl
theorem size : (lowered program).size = 1191 := rfl

theorem length (pc : ℕ) : (code pc).length = 1191 := by
  rw [code,image,LinftySVP.Algorithm.Structured.fragment_length,size]

theorem sites {P : Program} {pc : ℕ} (h : At P pc (code pc)) :
    At P pc (Transfers.program save pc) ∧
    At P (pc+8) (MatrixDraw.code (pc+8)) ∧
    At P (pc+116) (Transfers.program args (pc+116)) ∧
    At P (pc+119) (image reserve (pc+119)) ∧
    At P (pc+125) (Transfers.program install (pc+125)) ∧
    At P (pc+135) (RouteBatch.onlineCode (pc+135)) ∧
    At P (pc+1167) (AppendRoots.code (pc+1167)) ∧
    At P (pc+1187) (Transfers.program restart (pc+1187)) :=
  ⟨h.first.first.first.first.first,h.first.first.first.first.second,
    h.first.first.first.second.first,h.first.first.first.second.second.first,
    h.first.first.first.second.second.second,h.first.first.second,h.first.second,h.second⟩

#print axioms program
#print axioms code
#print axioms sites
#print axioms Args.collect
#print axioms Args.signed
#print axioms Args.coeff
#print axioms save
#print axioms bridge
#print axioms tree
#print axioms withAppend
#print axioms reserve
end CVPRelease.EmptyTree
