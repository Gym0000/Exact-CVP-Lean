import ExactCVP.ReleaseFilterPrice

/-! # Actual port conversion for two complete scans of the candidate grid -/
namespace CVPRelease.GridSwitch
open LinftySVP.Algorithm (Memory State Program bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (budget Checked Return window wide)
open CVP.Parameters (Schedule Fits Cost HasRate hot cold labels table)
open LinkRate (rank_rate const_rate scale_rate mul_zero_rate)
open Spec (Basis Coeff)
open Setup (size_self)
open scoped RSA.Machine.Primitives

def enter : Ops :=
  [.const r[20] 0,.add r[128] r[121] r[20],.add r[121] r[120] r[20],
   .add r[120] r[128] r[20],.add r[129] r[122] r[20],.add r[130] r[123] r[20]]

def leave : Ops :=
  [.const r[20] 0,.add r[131] r[122] r[20],.add r[132] r[123] r[20],
   .add r[121] r[128] r[20],.add r[122] r[129] r[20],.add r[123] r[130] r[20]]

def pre : Finset ℕ := {20,120,121,128,129,130}
def post : Finset ℕ := {20,121,122,123,131,132}

def program (pc : ℕ) := ScheduleRAM.code (block enter) pc ++
  (GridFilter.dualProgram (pc+6) ++ ScheduleRAM.code (block leave) (pc+326))

theorem dual_length (pc : ℕ) : (GridFilter.dualProgram pc).length = 320 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans GridFilter.dual_size

theorem length (pc : ℕ) : (program pc).length = 332 := by
  rw [program,List.length_append,List.length_append,dual_length,ScheduleRAM.block_length,
    ScheduleRAM.block_length];rfl

def width (c : Schedule) : Cost := fun n L =>
  59*n + 99 + AfterStream.limit c n L + FilterWidths.count n L

def price (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  (budget 6 (width c n L)).time + FilterPrice.cost c (pc+326) n L +
    (budget 6 (width c n L)).time

variable {m n H b j w : ℕ} {c : Schedule} {ρ δ : ℝ} {P : Program} {s v : State}

theorem width_rate (fit : Fits c ρ δ) : HasRate (width c) 0 :=
  (((scale_rate 59 rank_rate).add (const_rate 99)).add (AfterStream.limit_rate fit)).add
    FilterWidths.count_rate

theorem rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) 0 := by
  have w := (width_rate fit).add (const_rate 12)
  have k := mul_zero_rate ((const_rate 28).add (SvcRate.pow_rate w 2)) (const_rate 6)
  exact (k.add (FilterPrice.rate fit (pc+326))).add k

structure Held (c : Schedule) (n : ℕ) (u : Memory) : Prop where
  low : u 128 = (cold c n:ℤ)
  bits : u 129 = (labels c n:ℤ)
  goal : u 130 = (table n:ℤ)

theorem limits (c : Schedule) (n : ℕ) (lim : 59*n+99 ≤ w) :
    (hot c n).size ≤ w ∧ (cold c n).size ≤ w ∧ (labels c n).size ≤ w ∧ (table n).size ≤ w := by
  obtain ⟨a,d,h⟩ := GridArgs.nested c n
  have ht : table n ≤ 59*n+99 := Nat.div_le_self ..
  exact ⟨(size_self _).trans (by omega),(size_self _).trans (by omega),
    (size_self _).trans (by omega),(size_self _).trans (by omega)⟩

theorem start (counters : GridArgs.Counters c n H s.mem) (lim : 59*n+99 ≤ w)
    (live : s.halted = false) (site : Guest.Placed P s.pc (ScheduleRAM.code (block enter) s.pc)) :
    ∃ z, Return P enter w 6 pre s z ∧ Held c n z.mem ∧
      z.mem 120 = (cold c n:ℤ) ∧ z.mem 121 = (hot c n:ℤ) := by
  obtain ⟨hi,lo,lab,t⟩ := limits c n lim
  have safe : safeBlock (window w) enter s.mem := by
    simp [enter,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,counters.upper,counters.lower,counters.tags,
      counters.hotTable,wide hi,wide lo,wide lab,wide t]
    simp [window]
  have stores : writesIn pre enter s.mem := by
    simp [enter,pre,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have ok : Checked w enter s.mem (evalBlock enter s.mem) pre := ⟨safe,stores,rfl⟩
  obtain ⟨z,r,eq⟩ := ok.placed (n:=6) rfl rfl (by decide) rfl live site
  refine ⟨z,r,⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [eq,enter,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,
      counters.upper,counters.lower,counters.tags,counters.hotTable]

theorem finish (old : Held c n s.mem) (lim : 59*n+99 ≤ w)
    (base : s.mem 122 = (b:ℤ)) (card : s.mem 123 = (j:ℤ)) (hb : b.size ≤ w) (hj : j.size ≤ w)
    (live : s.halted = false) (site : Guest.Placed P s.pc (ScheduleRAM.code (block leave) s.pc)) :
    ∃ z, Return P leave w 6 post s z ∧ z.mem 131 = (b:ℤ) ∧ z.mem 132 = (j:ℤ) ∧
      z.mem 121 = (cold c n:ℤ) ∧ z.mem 122 = (labels c n:ℤ) ∧ z.mem 123 = (table n:ℤ) := by
  obtain ⟨_,lo,lab,t⟩ := limits c n lim
  have safe : safeBlock (window w) leave s.mem := by
    simp [leave,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,old.low,old.bits,old.goal,base,card,
      wide hb,wide hj,wide lo,wide lab,wide t]
    simp [window]
  have stores : writesIn post leave s.mem := by
    simp [leave,post,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have ok : Checked w leave s.mem (evalBlock leave s.mem) post := ⟨safe,stores,rfl⟩
  obtain ⟨z,r,eq⟩ := ok.placed (n:=6) rfl rfl (by decide) rfl live site
  refine ⟨z,r,?_,?_,?_,?_,?_⟩ <;>
    simp [eq,leave,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,Finsupp.update_apply,
      old.low,old.bits,old.goal,base,card]

theorem keeps {i b u r : ℕ} (hb : 257 ≤ b) (hi : 124 ≤ i) (hj : i ≤ 199) :
    i ∉ GridFilter.dualWrites b u r := by
  have off (p j : ℕ) (hp : 257 ≤ p) : i ∉ GridFilter.writes p j := by
    rw [GridFilter.mem_writes,GridFilter.mem_scratch]
    rintro (_|(_|_)|_)
    · omega
    · next h => have := WindowStep.mem_writes.mp (WindowStep.search_sub h); omega
    · omega
    · omega
  rw [GridFilter.dualWrites,Finset.mem_union,Finset.mem_union]
  have a := off b u hb
  have b' := off (b+2*u) r (by omega)
  simp [a,b',GridFilter.switchWrites];omega

#print axioms program
#print axioms length
#print axioms start
#print axioms finish
#print axioms keeps
#print axioms rate
end CVPRelease.GridSwitch
