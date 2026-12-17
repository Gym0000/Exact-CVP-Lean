import ExactCVP.ReleaseTreeHeadRows

/-! # Computing fresh reverse rows from a shared integer chart

In this variant the array at 155 holds the first c integer cache lines
followed by their c target projections. The actual shear remains at 118.
The logical reverse rows occupy the new interval beginning at 113. The
tape starts immediately after that interval. Neither range is read before
initialization. Registers 113 and 155 themselves remain unchanged.
-/

namespace CVPRelease.TreeHead.Cached

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open ShearRAM (rowLen batchText batchWrites batchTicks)

open ScheduleRAM (Checked window)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

/-- Prepare the descending batch reader and update just two leaf ports. -/
def setupOps : Ops :=
  [.const r[20] 0, .add r[210] r[225] r[20], .add r[211] r[251] r[20],
   .add r[212] r[228] r[20], .mul r[213] r[211] r[210],
   .add r[227] r[213] r[211], .add r[227] r[227] r[227],
   .add r[213] r[212] r[213], .add r[214] r[229] r[20],
   .add r[215] r[113] r[20], .add r[228] r[113] r[20], .add r[227] r[113] r[227]]

def setupWrites : Finset ℕ := {20,210,211,212,213,214,215,227,228}

theorem mem_setup {i : ℕ} :
    i ∈ setupWrites ↔ i = 20 ∨ (210 ≤ i ∧ i ≤ 215) ∨ i = 227 ∨ i = 228 := by
  simp only [setupWrites,Finset.mem_insert,Finset.mem_singleton]
  omega

def finish : Text := .seq (block setupOps) (.seq batchText LeafPorts.text)
def text : Text := .seq (block (Transfers.ops save))
  (.seq MatrixDraw.text (.seq (block (Transfers.ops wire)) finish))
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem text_size : (lowered text).size = 308 := rfl
theorem image_length (pc : ℕ) : (image pc).length = 308 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,text_size]

theorem placement {P : Program} {pc : ℕ} (site : At P pc (image pc)) :
    Guest.Placed P pc (Transfers.program save pc) ∧
    At P (pc+8) (MatrixDraw.code (pc+8)) ∧
    Guest.Placed P (pc+116) (Transfers.program wire (pc+116)) ∧
    Guest.Placed P (pc+130) (ScheduleRAM.code (block setupOps) (pc+130)) ∧
    At P (pc+142) (fragment ctl (lowered batchText) (pc+142)) ∧
    At P (pc+273) (LeafPorts.image (pc+273)) :=
  ⟨site.first,site.second.first,site.second.second.first,site.second.second.second.first,
   site.second.second.second.second.first,site.second.second.second.second.second⟩

def setupWidth (n c dst : ℕ) := n.size + c.size + dst.size

structure Installed (n c src mat dst : ℕ) (u : Memory) : Prop where
  rank : u 210 = n
  cut : u 211 = c
  line : u 212 = src
  target : u 213 = ((src+c*n : ℕ) : ℤ)
  shear : u 214 = mat
  chart : u 215 = dst
  free : u 227 = ((dst+c*rowLen n : ℕ) : ℤ)
  rows : u 228 = dst

theorem twice (n c : ℕ) : c*n+c+(c*n+c) = c*rowLen n := by
  unfold rowLen
  ring

theorem setup_checked {n c src mat dst : ℕ} {m : Memory}
    (rank : m 225 = n) (cut : m 251 = c) (line : m 228 = src)
    (shear : m 229 = mat) (chart : m 113 = dst)
    (old : src ≤ dst) (prior : mat ≤ dst) :
    ∃ u, Checked (setupWidth n c dst) setupOps m u setupWrites ∧ Installed n c src mat dst u := by
  have b := Nat.size_le_size old
  have t := Nat.size_le_size prior
  have prod : (c*n).size ≤ c.size+n.size := ScalarBounds.size_mul le_rfl le_rfl
  have plus : (c*n+c).size ≤ c.size+n.size+1 := ScalarBounds.size_add prod (Nat.le_add_right ..)
  have dbl : (c*n+c+(c*n+c)).size ≤ c.size+n.size+1+1 := ScalarBounds.size_add plus plus
  have safe : safeBlock (window (setupWidth n c dst)) setupOps m := by
    simp [setupOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,rank,cut,line,shear,chart,ScheduleRAM.operand_width,
      LinftySVP.Algorithm.addressBits,FasterSVP.RAM.bitsN]
    simp [window,setupWidth]
    simp only [← Nat.cast_mul,← Nat.cast_add,Setup.bits_nat]
    omega
  have wr : writesIn setupWrites setupOps m := by
    simp [setupOps,writesIn,Named.Op.lower,writeAddress,mem_setup]
  refine ⟨_,⟨safe,wr,rfl⟩,?_⟩
  constructor <;>
    simp [setupOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,rank,cut,line,shear,chart,
      ← twice]

#print axioms setupOps
#print axioms text
#print axioms image
#print axioms placement
#print axioms setup_checked
end CVPRelease.TreeHead.Cached
