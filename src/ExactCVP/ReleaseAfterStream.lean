import ExactCVP.ReleaseGridInput

/-! # Protecting the shared movement descriptors across a full Gram pass -/
namespace CVPRelease.AfterStream
open LinftySVP.Algorithm (State Program Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local)
open ScheduleRAM (Checked Return window budget)
open CVP.Parameters (Schedule Cost HasRate Fits)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open scoped RSA.Machine.Primitives

def enter : Ops :=
  [.const r[20] 0,.add r[215] r[244] r[20],.add r[216] r[245] r[20],
   .add r[217] r[212] r[20],.add r[113] r[220] r[20],.add r[114] r[224] r[20],
   .add r[115] r[231] r[20],.add r[116] r[246] r[20]]

def leave : Ops :=
  [.const r[20] 0,.add r[205] r[240] r[20],.add r[210] r[231] r[20],
   .add r[212] r[232] r[20],.add r[220] r[113] r[20],.add r[224] r[114] r[20],
   .add r[231] r[115] r[20],.add r[246] r[116] r[20]]

def before : Finset ℕ := {20,215,216,217,113,114,115,116}
def after : Finset ℕ := {20,205,210,212,220,224,231,246}

structure FitsIn (w : ℕ) (s : Memory) : Prop where
  x : bits (s 244) ≤ w
  u : bits (s 245) ≤ w
  f : bits (s 212) ≤ w
  e : bits (s 220) ≤ w
  o : bits (s 224) ≤ w
  h : bits (s 231) ≤ w
  a : bits (s 246) ≤ w

structure Saved (s v : Memory) : Prop where
  e : v 113 = s 220
  o : v 114 = s 224
  h : v 115 = s 231
  a : v 116 = s 246

structure FitsOut (w : ℕ) (s : Memory) : Prop where
  rank : bits (s 240) ≤ w
  cache : bits (s 231) ≤ w
  next : bits (s 232) ≤ w
  e : bits (s 113) ≤ w
  o : bits (s 114) ≤ w
  h : bits (s 115) ≤ w
  a : bits (s 116) ≤ w

variable {s z : State} {v y : Memory} {w m n f : ℕ} {H : Program}
  {c : Schedule} {A : Basis m n} {t : Fin m → ℚ} {a : Bases}
  {x : Tapes n} {us : List (Coeff n)} {ρ δ : ℝ}

theorem copy {i : ℤ} (h : bits i ≤ w) : bits i ≤ ((window w).env 0).width := by
  rw [ScheduleRAM.operand_width];omega

theorem start (h : FitsIn w s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (ScheduleRAM.code (block enter) s.pc)) :
    ∃ z, Return H enter w 8 before s z ∧ Saved s.mem z.mem ∧
      z.mem 215 = s.mem 244 ∧ z.mem 216 = s.mem 245 ∧ z.mem 217 = s.mem 212 := by
  have safe : safeBlock (window w) enter s.mem := by
    simp [enter,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,copy h.x,copy h.u,copy h.f,copy h.e,
      copy h.o,copy h.h,copy h.a]
    simp [window]
  have stores : writesIn before enter s.mem := by
    simp [enter,before,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have checked : Checked w enter s.mem (evalBlock enter s.mem) before := ⟨safe,stores,rfl⟩
  obtain ⟨z,path,eq⟩ := checked.placed (n:=8) rfl rfl (by decide) rfl live site
  refine ⟨z,path,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [eq,enter,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply]

theorem stop (h : FitsOut w s.mem) (saved : Saved v s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (ScheduleRAM.code (block leave) s.pc)) :
    ∃ z, Return H leave w 8 after s z ∧
      z.mem 205 = s.mem 240 ∧ z.mem 210 = s.mem 231 ∧ z.mem 212 = s.mem 232 ∧
      z.mem 220 = v 220 ∧ z.mem 224 = v 224 ∧ z.mem 231 = v 231 ∧ z.mem 246 = v 246 := by
  have safe : safeBlock (window w) leave s.mem := by
    simp [leave,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,copy h.rank,copy h.cache,copy h.next,
      copy h.e,copy h.o,copy h.h,copy h.a]
    simp [window]
  have stores : writesIn after leave s.mem := by
    simp [leave,after,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have checked : Checked w leave s.mem (evalBlock leave s.mem) after := ⟨safe,stores,rfl⟩
  obtain ⟨z,path,eq⟩ := checked.placed (n:=8) rfl rfl (by decide) rfl live site
  refine ⟨z,path,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [eq,leave,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,
      saved.e,saved.o,saved.h,saved.a]

def program (pc : ℕ) := ScheduleRAM.code (block enter) pc ++
  (RawCache.program (pc+8) ++ ScheduleRAM.code (block leave) (pc+191))

theorem length (pc : ℕ) : (program pc).length = 199 := by
  rw [program,List.length_append,List.length_append,ScheduleRAM.block_length,
    RawCache.program_length,ScheduleRAM.block_length];rfl

def width (c : Schedule) : Cost := fun n L =>
  MoveLimits.width c n L + StreamCharge.cap c n L + L + 2*n + 5
def price (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  (budget 8 (width c n L)).time + Update.cacheFee (pc+8) n L (StreamCharge.cap c n L) +
    (budget 8 (width c n L)).time

theorem width_rate (fit : Fits c ρ δ) : HasRate (width c) 0 :=
  ((((MoveLimits.width_rate c).add (StreamCharge.cap_rate fit)).add length_rate).add
    (scale_rate 2 rank_rate)).add (const_rate 5)

theorem price_rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) 0 := by
  have d := (width_rate fit).add (const_rate 12)
  have b := mul_zero_rate ((const_rate 28).add (SvcRate.pow_rate d 2)) (const_rate 8)
  exact (b.add (Update.cacheFee_rate (StreamCharge.cap_rate fit) (pc+8))).add b

#print axioms program
#print axioms start
#print axioms stop
#print axioms length
#print axioms price_rate
end CVPRelease.AfterStream
