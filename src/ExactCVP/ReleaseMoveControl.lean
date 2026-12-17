import ExactCVP.ReleaseGridGate

/-! # Direct transfers around the movement-count routine

The input profile is live before the 155-instruction count. Its
overwritten fields are saved explicitly. The next output array starts
at the current free address. The word after the last output is reserved
for the beginning of the caller-owned save area.
-/
namespace CVPRelease.MoveControl
open LinftySVP.Algorithm (Memory State Program bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open CVP.Parameters (Schedule)
open Spec (Basis)
open FlagImage (Local)
open scoped RSA.Machine.Primitives

variable {s z : State} {v y : Memory} {B m n b o g k w p q : ℕ} {H : Program} {e : ℤ}
    {A : Basis m n} {c : Schedule}

def initOps : Ops :=
  [.const r[20] 0,
   .add r[100] r[241] r[20], .add r[101] r[232] r[20], .add r[102] r[243] r[20],
   .add r[104] r[224] r[20], .add r[214] r[251] r[20],
   .add r[110] r[236] r[20], .add r[111] r[237] r[20], .add r[112] r[238] r[20]]

def initWrites : Finset ℕ := {20,100,101,102,104,214,110,111,112}

structure Header (m b o g k w q : ℕ) (e : ℤ) (v : Memory) : Prop where
  rows : v 241 = (m:ℤ)
  mat : v 232 = (b:ℤ)
  den : v 243 = e
  free : v 224 = (o:ℤ)
  divisor : v 251 = (q:ℤ)
  grid : v 236 = (g:ℤ)
  length : v 237 = (k:ℤ)
  width : v 238 = (w:ℤ)

structure Saved (m b o g k w : ℕ) (e : ℤ) (v : Memory) : Prop where
  rows : v 100 = (m:ℤ)
  mat : v 101 = (b:ℤ)
  den : v 102 = e
  free : v 104 = (o:ℤ)
  grid : v 110 = (g:ℤ)
  length : v 111 = (k:ℤ)
  width : v 112 = (w:ℤ)

def inputBits (m b o g k w q : ℕ) (e : ℤ) :=
  m.size + b.size + o.size + g.size + k.size + w.size + q.size + bits e

theorem init_check (a : Header m b o g k w q e v) (le : inputBits m b o g k w q e ≤ B) :
    ∃ u, Checked B initOps v u initWrites ∧ Saved m b o g k w e u ∧ u 214 = (q:ℤ) := by
  unfold inputBits at le
  have we : bits e ≤ ((window B).env 0).width := by rw [operand_width]; omega
  have safe : safeBlock (window B) initOps v := by
    simp [initOps,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,
      instruction,eval,operands,memoryAddresses,Finsupp.update_apply,a.rows,a.mat,a.den,
      a.free,a.divisor,a.grid,a.length,a.width,we,
      wide (B:=B) (x:=m) (by omega),
      wide (B:=B) (x:=b) (by omega),
      wide (B:=B) (x:=o) (by omega),
      wide (B:=B) (x:=g) (by omega),
      wide (B:=B) (x:=k) (by omega),
      wide (B:=B) (x:=w) (by omega),
      wide (B:=B) (x:=q) (by omega)]
    simp [window]
  have stores : writesIn initWrites initOps v := by
    simp [initOps,initWrites,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  refine ⟨_,⟨safe,stores,rfl⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [initOps,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,
      a.rows,a.mat,a.den,a.free,a.divisor,a.grid,a.length,a.width]

theorem Saved.keep (a : Saved m b o g k w e v) (keep : SameOutside MoveCount.writes v y) :
    Saved m b o g k w e y :=
  ⟨(keep _ (by decide)).trans a.rows,(keep _ (by decide)).trans a.mat,
    (keep _ (by decide)).trans a.den,(keep _ (by decide)).trans a.free,
    (keep _ (by decide)).trans a.grid,(keep _ (by decide)).trans a.length,
    (keep _ (by decide)).trans a.width⟩

def program (pc : ℕ) := code (block initOps) pc ++ MoveCount.code (pc+9)

theorem length (pc : ℕ) : (program pc).length = 164 := by
  rw [program,List.length_append,block_length,MoveCount.code,GridRAM.image,
    LinftySVP.Algorithm.Structured.fragment_length,MoveCount.text_size]
  rfl

def writes := initWrites ∪ MoveCount.writes

theorem preserve (fr : SameOutside writes v y) (j : ℕ) (hj : 219 ≤ j ∧ j ≤ 229 ∨
    239 ≤ j ∧ j ≤ 255 ∨ j = 209 ∨ 257 ≤ j) : y j = v j := by
  apply fr
  simp only [writes,Finset.mem_union,MoveCount.mem_writes,initWrites,Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem placed {L : ℕ} (a : Header m b o g k w c.q e s.mem) (le : inputBits m b o g k w c.q e ≤ B)
    (pointer : s.mem 209 = (p:ℤ)) (words : WordsAt s.mem p (Spec.basisFields A))
    (high : 257 < p) (bound : p ≤ MainPrice.space n L)
    (dim : m ≤ L) (size : (Spec.svpBits A).length ≤ InputBounds.W L)
    (live : s.halted = false) (here : Guest.Placed H s.pc (program s.pc)) :
    ∃ z, Local H s z ((budget 9 B).time + MainPrice.setup c (s.pc+9) n L) ∧
      z.pc = s.pc+164 ∧ SameOutside writes s.mem z.mem ∧ Saved m b o g k w e z.mem ∧
      MoveCount.Result A c p z.mem := by
  unfold program at here
  obtain ⟨_,doInit,saved,div⟩ := init_check a le
  obtain ⟨x,jump,eq⟩ := doInit.placed (n:=9) rfl rfl (by decide) rfl live (Compile.placed_left here)
  have first : Local H s x (budget 9 B).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),jump.run_eq⟩,jump.paid,jump.live⟩
  rw [← eq] at saved div
  have input : MoveCount.Input A c p x.mem :=
    ⟨(jump.frame _ (by decide)).trans pointer,div,wordsAt_frame words jump.frame (by
      apply Finset.disjoint_left.mpr
      intro i hi hj; rw [mem_rg] at hj; simp [initWrites] at hi; omega)⟩
  have site := Compile.placed_right here
  rw [show (code (block initOps) s.pc).length = 9 from rfl,← jump.next] at site
  obtain ⟨log,z,path⟩ := MoveCount.placed_run high input jump.live site
  have spent := path.time_at size le_rfl path.member
  rw [DenomRAM.addrLen_eq,DenomRAM.addrLen_eq] at spent
  have bill := spent.trans (Nat.add_le_add_left (MainPrice.setup_le dim bound) _)
  have count := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks path.member path.live).trans bill)
  have last : Local H x z (MainPrice.setup c x.pc n L) := ⟨⟨_,count,path.law⟩,bill,path.live⟩
  rw [jump.next] at last
  have fr := path.cert.path.frame
  refine ⟨z,first.join last,by rw [path.pc,jump.next],?_,saved.keep fr,path.cert.result⟩
  intro i hi
  rw [writes,Finset.mem_union,not_or] at hi
  exact (fr i hi.2).trans (jump.frame i hi.1)

#print axioms program
#print axioms placed
end CVPRelease.MoveControl
