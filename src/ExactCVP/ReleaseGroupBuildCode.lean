import ExactCVP.ReleaseGroupBuildLayout

/-! # The two paid adapters and the complete returning text -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open RSA.Machine.Primitives

/-- Use 213 for zero and 214 for the two products r*n and r*m in turn.
Products and bases are computed even when an array has length zero. -/
def rowOps : Ops :=
  [.const r[213] 0,
   .add r[225] r[248] r[213],
   .mul r[214] r[221] r[211],
   .add r[226] r[225] r[214],
   .add r[227] r[226] r[214],
   .add r[229] r[227] r[221],
   .mul r[214] r[221] r[210],
   .add r[230] r[229] r[214],
   .add r[215] r[230] r[214],
   .add r[219] r[215] r[211]]

/-- MatVec borrows 200 and 202, so the sort arguments are installed
after both row passes. Register 249 skips the entire descriptor capacity. -/
def orderOps : Ops :=
  [.mul r[201] r[220] r[210],
   .add r[201] r[219] r[201],
   .add r[207] r[201] r[221],
   .add r[208] r[207] r[221],
   .add r[204] r[208] r[221],
   .add r[249] r[221] r[221],
   .add r[249] r[204] r[249],
   .const r[203] 0,
   .add r[200] r[227] r[203],
   .add r[202] r[221] r[203],
   .add r[206] r[211] r[203]]

def rowRegs : Finset ℕ := {213,214,215,219,225,226,227,229,230}
def orderRegs : Finset ℕ := rg 200 9 ∪ {249}

def buildText : Text :=
  .seq (block rowOps) (.seq OtherRows.pipelineText (.seq (block orderOps) GroupOrder.groupOrder))

def program (pc : ℕ) : Program := fragment ctl (lowered buildText) pc

theorem build_clean : coinFree (lowered buildText) = true :=
  coinFree_seq rfl (coinFree_seq OtherRows.pipeline_clean (coinFree_seq rfl GroupOrder.groupOrder_clean))

theorem build_size : (lowered buildText).size = 415 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 415 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, build_size]

def ticks (r v m n : ℕ) := 10 + (OtherRows.pipelineTicks r v m n + (11 + GroupOrder.ticks r n))

def Plan.orderWrites (l : Plan) (r g : ℕ) :=
  GroupOrder.writes l.sorted l.tab l.stop l.desc r g

def Plan.writes (l : Plan) (r v m n g : ℕ) :=
  rowRegs ∪ (OtherRows.pipelineWrites l.left l.right r v m n ∪ (orderRegs ∪ l.orderWrites r g))

/-- A common footprint, using the number of actually emitted pairs. -/
def writes (x : Sources) (r v m n g : ℕ) := (plan x r v m n).writes r v m n g

theorem ticks_eq (r v m n : ℕ) :
    ticks r v m n = 38 + r*(m*(20*n+42)+21*n+61) +
      v*(25+12*n+m*(10*n+27)) + (n*(65*r+27)+63*r+31) := by
  rw [ticks, OtherRows.pipeline_rate, GroupOrder.ticks]
  omega

/-- A polynomial per occurrence with no factor depending on either list length. -/
def rate (m n : ℕ) := 38 + (m*(20*n+42)+21*n+61) +
  (25+12*n+m*(10*n+27)) + 65*(n+1)

theorem ticks_le (r v m n : ℕ) : ticks r v m n ≤ (r+v+1)*rate m n := by
  let a := m*(20*n+42)+21*n+61
  let b := 25+12*n+m*(10*n+27)
  let c := 65*(n+1)
  have s : GroupOrder.ticks r n ≤ (r+v+1)*c := by
    rw [Nat.mul_comm (r+v+1)]
    exact (GroupOrder.ticks_le ..).trans (Nat.mul_le_mul_left _ (by omega))
  have ha := Nat.mul_le_mul_right a (show r ≤ r+v+1 by omega)
  have hb := Nat.mul_le_mul_right b (show v ≤ r+v+1 by omega)
  rw [ticks, OtherRows.pipeline_rate, rate, Nat.mul_add (r+v+1), Nat.mul_add (r+v+1),
    Nat.mul_add (r+v+1) 38]
  change 10 + (17 + r*a + v*b + (11 + GroupOrder.ticks r n)) ≤
    (r+v+1)*38 + (r+v+1)*a + (r+v+1)*b + (r+v+1)*c
  omega

#print axioms rowOps
#print axioms orderOps
#print axioms buildText
#print axioms program
#print axioms ticks
#print axioms rate
#print axioms build_clean
#print axioms build_size
#print axioms ticks_le

end CVPRelease.GroupBuild
