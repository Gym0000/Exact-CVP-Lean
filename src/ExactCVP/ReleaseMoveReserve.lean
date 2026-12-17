import ExactCVP.ReleaseMoveControl
import ExactCVP.ReleaseMoveOne

/-! # Computing the output bank and the address of the first free sample -/
namespace CVPRelease.MoveReserve
open LinftySVP.Algorithm (State Program bits addressBits)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open FlagImage (Local)
open scoped RSA.Machine.Primitives

variable {s : State} {H : Program} {m b o g r w h k n u B : ℕ} {e : ℤ}

/-- Exactly the saved caller words between the output end and temporary data. -/
def slots : ℕ := 28
def record (o k n : ℕ) := o+k*n
def next (o k n : ℕ) := record o k n + slots

def prepare : Ops :=
  [.const r[20] 0, .add r[103] r[230] r[20], .add r[105] r[232] r[20],
   .add r[210] r[240] r[20], .add r[211] r[231] r[20], .mul r[21] r[105] r[210],
   .add r[106] r[104] r[21], .const r[21] 28, .add r[212] r[106] r[21]]

def writes : Finset ℕ := {20,21,103,105,210,211,106,212}

def width (n o u h k : ℕ) := n.size + o.size + u.size + h.size + k.size + 7

theorem enough : (next o k n).size ≤ width n o u h k := by
  have prod := IssuedClip.product_size k n
  have out := ClipRAM.sum_width o (k*n)
  have endAt := ClipRAM.sum_width (o+k*n) slots
  have c : slots.size = 5 := by decide
  unfold next record width; omega

theorem charge (dim : s.mem 240 = (n:ℤ))
    (header : MoveControl.Saved m b o g r w e s.mem)
    (args : MoveCount.MoveOne u h k s.mem) (le : width n o u h k ≤ B)
    (live : s.halted = false) (site : Guest.Placed H s.pc (code (block prepare) s.pc)) :
    ∃ t, Return H prepare B 9 writes s t ∧
      MoveOne.Caller m b u o e t.mem ∧ MoveInit.Entry t.mem (next o k n) n h ∧
      t.mem 105 = (k:ℤ) ∧ t.mem 106 = (record o k n:ℤ) := by
  have endAt := enough.trans le
  have middle : (record o k n).size ≤ B :=
    (Nat.size_le_size (Nat.le_add_right _ slots)).trans endAt
  have size : (k*n).size ≤ B := (Nat.size_le_size (Nat.le_add_left _ o)).trans middle
  unfold width at le
  have slotsize : addressBits 28 ≤ ((window B).env 0).width := wide
    (le_trans (by decide : (28:ℕ).size ≤ 7) (by omega))
  have times : (k:ℤ)*n = ((k*n:ℕ):ℤ) := (Int.natCast_mul ..).symm
  have plus : (o:ℤ)+((k*n:ℕ):ℤ) = (record o k n:ℤ) := (Int.natCast_add ..).symm
  have last : (record o k n:ℤ) + 28 = (next o k n:ℤ) := (Int.natCast_add _ slots).symm
  have charge₁ : bits ((k:ℤ)*n) ≤ ((window B).env 0).width := by rw [times]; exact wide size
  have charge₂ : bits ((o:ℤ)+(k:ℤ)*n) ≤ ((window B).env 0).width := by
    rw [times,plus]; exact wide middle
  have safe : safeBlock (window B) prepare s.mem := by
    simp [prepare,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,header.free,dim,args.exponent,args.remaining,
      args.height,wide (B:=B) (x:=u) (by omega),wide (B:=B) (x:=k) (by omega),
      wide (B:=B) (x:=n) (by omega),wide (B:=B) (x:=h) (by omega),wide (B:=B) (x:=o) (by omega),
      charge₁,charge₂]
    simp [window]
    exact slotsize
  have stores : writesIn writes prepare s.mem := by
    simp [prepare,writes,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have checked : Checked B prepare s.mem (evalBlock prepare s.mem) writes := ⟨safe,stores,rfl⟩
  obtain ⟨t,run,eq⟩ := checked.placed (n:=9) rfl rfl (by decide) rfl live site
  refine ⟨t,run,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [eq,prepare,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
      Finsupp.update_apply,header.rows,header.mat,header.den,header.free,
      dim,args.exponent,args.height,args.remaining] <;> rw [times,plus]; exact last

def relocate : Ops := [.const r[20] 0, .add r[106] r[104] r[20]]

theorem return_address (ptr : s.mem 104 = (o:ℤ)) (live : s.halted = false)
    (site : Guest.Placed H s.pc (code (block relocate) s.pc)) :
    ∃ t, Return H relocate o.size 2 {20,106} s t ∧ t.mem 106 = (o:ℤ) := by
  have safe : safeBlock (window o.size) relocate s.mem := by
    simp [relocate,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,ptr,wide (x:=o) le_rfl]
    simp [window]
  have stores : writesIn {20,106} relocate s.mem := by
    simp [relocate,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have checked : Checked o.size relocate s.mem (evalBlock relocate s.mem) {20,106} :=
    ⟨safe,stores,rfl⟩
  obtain ⟨t,run,eq⟩ := checked.placed (n:=2) rfl rfl (by decide) rfl live site
  exact ⟨t,run,by simp [eq,relocate,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
    Finsupp.update_apply,ptr]⟩

#print axioms prepare
#print axioms relocate
#print axioms enough
#print axioms charge
#print axioms return_address
end CVPRelease.MoveReserve
