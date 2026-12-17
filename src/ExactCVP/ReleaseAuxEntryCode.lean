import ExactCVP.ReleaseLayerCache
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # A returning auxiliary prelude

The one zero written at 142 doubles as the additive identity for the
copies. The rank and free pointer are the actual LayerCache returns.
The mode bit comes from the noninitial SpineRise record.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

def installOps : Ops :=
  [.const r[142] 0, .add r[140] r[161] r[142], .add r[141] r[186] r[142],
   .add r[143] r[186] r[142], .add r[144] r[173] r[142], .const r[145] 6,
   .add r[146] r[185] r[142], .add r[147] r[179] r[142]]

def installText : Text := block installOps
def installWrites := rg 140 8
def installWindow (n l i f : ℕ) := ScheduleRAM.window (n.size+l.size+i.size+f.size)
def installPrice (n l i f pc : ℕ) := (installWindow n l i f).unit (pc+8) * 8

def prepareText : Text := .seq LayerScale.text (block (Transfers.ops LayerScale.load))
def weightText : Text := .seq prepareText WeightFrame.text
def chartText : Text := .seq (block (Transfers.ops LayerTables.wire)) ChartPack.text
def tablesText : Text := .seq weightText chartText
def text : Text := .seq LayerCache.text (.seq installText tablesText)
def program := GramRAM.code text

theorem seq_code (a b : Text) (pc : ℕ) :
    GramRAM.code (.seq a b) pc =
      GramRAM.code a pc ++ GramRAM.code b (pc+(lowered a).size) :=
  LinftySVP.Algorithm.Structured.fragment_seq ..

theorem prepare_image (pc : ℕ) : GramRAM.code prepareText pc = LayerScale.pre pc := by
  rw [prepareText,seq_code]
  rfl

theorem weight_image (pc : ℕ) : GramRAM.code weightText pc = LayerWeight.program pc := by
  rw [weightText,seq_code,prepare_image]
  rfl

theorem chart_image (pc : ℕ) : GramRAM.code chartText pc = LayerTables.suffix pc := by
  rw [chartText,seq_code]
  rfl

theorem tables_image (pc : ℕ) : GramRAM.code tablesText pc = LayerTables.program pc := by
  rw [tablesText,seq_code,weight_image,chart_image]
  rfl

/-- The linked subprograms are identical instruction lists at their actual PCs. -/
theorem image (pc : ℕ) : program pc =
    LayerCache.program pc ++
      (GramRAM.code installText (pc+316) ++ LayerTables.program (pc+324)) := by
  rw [program,text,seq_code,seq_code,tables_image]
  rfl

theorem size : (lowered text).size = 1082 := rfl
theorem length (pc : ℕ) : (program pc).length = 1082 := GramRAM.code_length ..
theorem deterministic : coinFree (lowered text) = true := rfl

variable {n l i f : ℕ} {v : Memory} {s : State}

theorem install_exact (rank : v 161 = (n:ℤ)) (current : v 186 = (l:ℤ))
    (idx : v 173 = (i:ℤ)) (free : v 185 = (f:ℤ)) (emit : v 179 = 1) :
    ForestArgs.Exact (installWindow n l i f) installText v 8 installWrites
      (ForestArgs.Input (emitArgs n l i f)) := by
  let W := installWindow n l i f
  have width : (W.env 0).width = n.size+l.size+i.size+f.size+11 :=
    ScheduleRAM.operand_width _
  have wn : addressBits n ≤ (W.env 0).width := by change n.size ≤ _; omega
  have wl : addressBits l ≤ (W.env 0).width := by change l.size ≤ _; omega
  have wi : addressBits i ≤ (W.env 0).width := by change i.size ≤ _; omega
  have wf : addressBits f ≤ (W.env 0).width := by change f.size ≤ _; omega
  have w6 : bits 6 ≤ (W.env 0).width := by rw [width]; exact le_trans (by decide : bits 6 ≤ 11) (by omega)
  have w1 : 1 ≤ (W.env 0).width := WarmTargets.one_width _
  apply ForestArgs.Exact.block (W:=W) installOps
  · simp [installOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,rank,current,idx,free,emit,wn,wl,wi,wf,w6,w1]
    simp [W,installWindow,ScheduleRAM.window]
  · simp [installOps,writesIn,Named.Op.lower,writeAddress,installWrites,mem_rg]
  · constructor <;> simp [installOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      rank,current,idx,free,emit,emitArgs]

/-- This block only touches the eight argument words, even at intermediate ticks. -/
theorem install (rank : s.mem 161 = (n:ℤ)) (current : s.mem 186 = (l:ℤ))
    (idx : s.mem 173 = (i:ℤ)) (free : s.mem 185 = (f:ℤ)) (emit : s.mem 179 = 1)
    (live : s.halted = false) :
    ∃ z, PickRow.Return (installWindow n l i f) installText s z 8 installWrites ∧
      ForestArgs.Input (emitArgs n l i f) z.mem := by
  obtain ⟨_,path,out,fr,wr⟩ := install_exact rank current idx free emit
  obtain ⟨z,eq,ret⟩ := PickRow.returning live path fr wr
  exact ⟨z,ret,eq.symm ▸ out⟩

#print axioms installOps
#print axioms text
#print axioms program
#print axioms image
#print axioms install

end CVPRelease.AuxEntry
