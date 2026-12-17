import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # The returning image and the singleton bootstrap -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program Instr State Memory bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (Checked Return budget window code)
open FlagImage (Local)

def bootOps : Ops :=
  [.const ⟨20,by decide⟩ 0,
   .add ⟨164,by decide⟩ ⟨217,by decide⟩ ⟨20,by decide⟩,
   .add ⟨167,by decide⟩ ⟨217,by decide⟩ ⟨20,by decide⟩,
   .const ⟨168,by decide⟩ 1]

def boot : Text := block bootOps
def bootWrites : Finset ℕ := {20,164,167,168}
def bootCost (free : ℕ) := (budget 4 free.size).time

/-- Labels in the supplied image are relative to its own first instruction.
Its fall-through address, also the relocation of label body.length, is the back edge. -/
def relocate (base : ℕ) (i : Instr) : Instr :=
  match i with
  | .jmpPos r dst => .jmpPos r (base+dst)
  | .const .. => i
  | .add .. => i
  | .sub .. => i
  | .mul .. => i
  | .ediv .. => i
  | .emod .. => i
  | .load .. => i
  | .store .. => i
  | .randBit .. => i
  | .halt => i

def header (pc : ℕ) := pc+4
def slot (pc : ℕ) := header pc + 72
def installed (body : Program) (pc : ℕ) := body.map (relocate (slot pc))
def back (body : Program) (pc : ℕ) := slot pc + body.length
def donePC (body : Program) (pc : ℕ) := back body pc + 1

def dispatch (body : Program) (pc : ℕ) : Program :=
  [.jmpPos 218 (slot pc), .jmpPos 164 (donePC body pc)]

/-- A single copy of the slot for all ranks, including all random branches. -/
def program (body : Program) (pc : ℕ) : Program :=
  code boot pc ++ (SpineRise.program (header pc) ++ (dispatch body pc ++
    (installed body pc ++ [.jmpPos 164 (header pc)])))

theorem boot_length (pc : ℕ) : (code boot pc).length = 4 := rfl

theorem program_length (body : Program) (pc : ℕ) :
    (program body pc).length = 77 + body.length := by
  simp only [program, List.length_append, boot_length, SpineRise.program_length,
    dispatch, List.length_cons, List.length_nil, installed, List.length_map]
  omega

theorem return_address (body : Program) (pc : ℕ) :
    donePC body pc = pc + (program body pc).length := by
  rw [program_length,donePC,back,slot,header]
  omega

structure Sites (P body : Program) (pc : ℕ) : Prop where
  init : At P pc (code boot pc)
  reader : At P (header pc) (SpineRise.program (header pc))
  test : P[header pc + 70]? = some (.jmpPos 218 (slot pc))
  leave : P[header pc + 71]? = some (.jmpPos 164 (donePC body pc))
  call : At P (slot pc) (installed body pc)
  again : P[back body pc]? = some (.jmpPos 164 (header pc))

variable {P body : Program} {pc free : ℕ} {s : State}

theorem sites (h : At P pc (program body pc)) : Sites P body pc := by
  unfold program at h
  have a := h.right
  rw [boot_length] at a
  have b := a.right
  rw [SpineRise.program_length] at b
  have c : At P (slot pc) (installed body pc ++ [.jmpPos 164 (header pc)]) := b.right
  have d := c.right
  rw [show (installed body pc).length = body.length from List.length_map _] at d
  exact ⟨h.left,a.left,b.left 0 (by simp [dispatch]),b.left 1 (by simp [dispatch]),
    c.left,d 0 (by simp)⟩

theorem Sites.fetch (h : Sites P body pc) (i : ℕ) (hi : i < body.length) :
    P[slot pc + i]? = some (relocate (slot pc) body[i]) := by
  rw [h.call i (by simpa [installed] using hi), installed, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem boot_run (ptr : s.mem 217 = (free : ℤ)) (live : s.halted = false)
    (site : At P s.pc (code boot s.pc)) :
    ∃ u, Return P bootOps free.size 4 bootWrites s u ∧ Local P s u (bootCost free) ∧
      Runs (window free.size) boot s.mem 4 bootWrites (fun v => v = u.mem) ∧
      PrefixIn boot s.mem 4 bootWrites ∧ SameOutside bootWrites s.mem u.mem ∧
      u.mem 164 = (free : ℤ) ∧ u.mem 167 = (free : ℤ) ∧ u.mem 168 = 1 := by
  have ok : Checked free.size bootOps s.mem (evalBlock bootOps s.mem) bootWrites := by
    constructor
    · simp [bootOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        instruction, eval, operands, memoryAddresses, Finsupp.update_apply, ptr,
        ScheduleRAM.operand_width, bits]
      simp [window]
      exact Nat.le_add_right free.size 11
    · simp [bootOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
        writeAddress, bootWrites]
    · rfl
  obtain ⟨u,mv,eq⟩ := ok.placed (n:=4) rfl rfl (by decide) rfl live site
  refine ⟨u,mv,⟨⟨4,?_,mv.run_eq⟩,mv.paid,mv.live⟩,mv.library,mv.written,mv.frame,?_⟩
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · simp [eq,bootOps,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
      Finsupp.update_apply,ptr]

#print axioms bootOps
#print axioms boot
#print axioms SpineRise.program
#print axioms ScheduleRAM.code
#print axioms relocate
#print axioms dispatch
#print axioms program
#print axioms boot_run
end CVPRelease.RiseLoop
