import ExactCVP.ReleaseRoundArenaCache

/-!
# Initializing the four read-only scorer registers

The cache returns its dimensions at 241 and 240 and its original score
pointers at 221 and 222. RoundImage.Base reads 165 through 168. This
fixed five-instruction adapter needs no high storage and does not depend
on the old values in those registers.
-/
namespace CVPRelease.RoundArena

open LinftySVP.Algorithm (Program State Memory bits run)
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis)
open ScheduleRAM (window budget)
open RoundImage (Branches)

variable {m n f a b w pc : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {P : Program} {s y : State} {u v : Memory} {branches : Branches}

def headerOps : Ops :=
  [.const r[20] 0, .add r[165] r[241] r[20], .add r[166] r[240] r[20],
   .add r[167] r[221] r[20], .add r[168] r[222] r[20]]

def header : Text := block headerOps
def headerCode (pc : ℕ) := ScheduleRAM.code header pc
def headerWrites : Finset ℕ := {20,165,166,167,168}

theorem header_fixed (pc : ℕ) : headerCode pc = headerCode 0 :=
  WalkAdvance.block_fixed headerOps pc 0

theorem header_length (pc : ℕ) : (headerCode pc).length = 5 :=
  ScheduleRAM.code_length header pc

def program (b : Branches) (pc : ℕ) : Program :=
  ColdCache.program pc ++ (headerCode (pc+239) ++ RoundImage.program b (pc+244))

theorem length (b : Branches) (pc : ℕ) :
    (program b pc).length = 244 + (RoundImage.program b (pc+244)).length := by
  rw [program,List.length_append,List.length_append,ColdCache.length,ColdCache.size_eq,header_length]
  omega

theorem sites (here : Guest.Placed P pc (program branches pc)) :
    Guest.Placed P pc (ColdCache.program pc) ∧ Guest.Placed P (pc+239) (headerCode (pc+239)) ∧
      Guest.Placed P (pc+244) (RoundImage.program branches (pc+244)) := by
  unfold program at here
  have tail := Compile.placed_right here
  rw [ColdCache.length,ColdCache.size_eq] at tail
  have last := Compile.placed_right tail
  rw [header_length] at last
  exact ⟨Compile.placed_left here,Compile.placed_left tail,last⟩

structure Header (P : Program) (w : ℕ) (s y : State) : Prop where
  path : ScheduleRAM.Return P headerOps w 5 headerWrites s y
  rows : y.mem 165 = s.mem 241
  cols : y.mem 166 = s.mem 240
  matrix : y.mem 167 = s.mem 221
  target : y.mem 168 = s.mem 222

theorem header_run (src : ColdCache.Input a b f B t s.mem)
    (hm : m ≤ w) (hn : n ≤ w) (hf : f.size ≤ w)
    (live : s.halted = false) (here : Guest.Placed P s.pc (headerCode s.pc)) :
    ∃ y, Header P w s y := by
  have wide {j k : ℕ} (eq : s.mem j = (k:ℤ)) (le : k.size ≤ w) :
      bits (s.mem j) ≤ ((window w).env 0).width := by
    rw [eq,Setup.bits_nat,ScheduleRAM.operand_width]
    omega
  have rows := wide src.rows ((Setup.size_self m).trans hm)
  have cols := wide src.rank ((Setup.size_self n).trans hn)
  have mat := wide src.matrixPtr
    ((Nat.size_le_size (Nat.le_of_add_right_le src.matrixEnd)).trans hf)
  have tgt := wide src.targetPtr
    ((Nat.size_le_size (Nat.le_of_add_right_le src.targetEnd)).trans hf)
  have safe : safeBlock (window w) headerOps s.mem := by
    simp [headerOps,safeBlock,safeOp,lower,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,rows,cols,mat,tgt]
    simp [window]
  have writes : writesIn headerWrites headerOps s.mem := by
    simp [headerOps,headerWrites,writesIn,lower,Op.writeAddress]
  have check : ScheduleRAM.Checked w headerOps s.mem (evalBlock headerOps s.mem) headerWrites :=
    ⟨safe,writes,rfl⟩
  obtain ⟨y,h,eq⟩ := check.placed (n := 5) rfl rfl (by decide) rfl live here
  refine ⟨y,h,?_,?_,?_,?_⟩ <;> simp [eq,evalBlock,headerOps,lower,Op.eval,Finsupp.update_apply]

namespace Header
variable (e : Header P w s y)
include e

theorem library :
    Runs (window w) header s.mem 5 headerWrites (fun v => v = y.mem) ∧
    PrefixIn header s.mem 5 headerWrites ∧ SameOutside headerWrites s.mem y.mem ∧
    run P 5 s = PMF.pure y ∧ y.time = s.time + Clear.blockCharge headerOps s.mem ∧
    ∀ j ≤ 5, ∀ z ∈ (run P j s).support, SameOutside headerWrites s.mem z.mem :=
  ⟨e.path.library,e.path.written,e.path.frame,e.path.run_eq,e.path.clock,
    fun _ hj _ hz => e.path.prefix_frame hj hz⟩

theorem paid : FlagImage.Local P s y (budget 5 w).time :=
  ⟨⟨5,Nat.le_mul_of_pos_left _ (by omega),e.path.run_eq⟩,e.path.paid,e.path.live⟩

theorem same (i : ℕ) (hi : 20 < i) (other : i < 165 ∨ 168 < i) : y.mem i = s.mem i :=
  e.path.frame i (by simp only [headerWrites,Finset.mem_insert,Finset.mem_singleton]; omega)

theorem data (src : ColdCache.Input a b f B t s.mem) {k : ℕ} (hw : 2*(Spec.cvpBits B t).length ≤ k) :
    TurnWinner.Data f k a b B t y.mem := by
  have fit := ScoreRAM.cleared_bits B t k
  rw [ScoreRAM.wireWidth,max_eq_right hw] at fit
  have ml := src.matrixHigh
  have tl := src.targetHigh
  exact ⟨ml,tl,src.matrixEnd,src.targetEnd,e.rows.trans src.rows,e.cols.trans src.rank,
    e.matrix.trans src.matrixPtr,e.target.trans src.targetPtr,
    fun i j => (e.same _ (by omega) (by omega)).trans (src.matrix i j),
    fun i => (e.same _ (by omega) (by omega)).trans (src.target i),fit.1,fit.2⟩

theorem table {X Y N d : ℕ} {xs ys : List Grid.Width} {rs : List TurnTable.Request}
    (prior : NextTurn.Table s.mem X xs Y ys N d rs) :
    NextTurn.Table y.mem X xs Y ys N d rs := by
  have trans := prior.suffix (skip := []) (rest := rs) (v := y.mem) rfl
    (fun i lo hi => e.same i (by omega) (by omega))
    (fun i hi => e.same i (by omega) (by omega))
    ((e.same 150 (by decide) (by decide)).trans prior.base)
    ((e.same 151 (by decide) (by decide)).trans prior.length)
  exact trans

end Header

#print axioms headerOps
#print axioms header
#print axioms headerCode
#print axioms headerWrites
#print axioms program
#print axioms sites
#print axioms header_run
#print axioms Header.library
#print axioms Header.data

end CVPRelease.RoundArena
