import ExactCVP.ReleaseIssuedClipLocal

/-! # An optional outer branch around the issued image -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit Segment)
open Spec (Coeff Basis)

def askPC (pc : ℕ) := pc + 22
def stopPC (pc sz : ℕ) := endPC (askPC pc) sz

/-- A positive request bit skips all no-call work. The no-call arm uses
the positive, preserved destination pointer to jump over the issued code. -/
def dispatchProgram (pc : ℕ) (S : Program) : Program :=
  [.jmpPos 227 (askPC pc)] ++ (localProgram (pc+1) ++
    ([.jmpPos 245 (stopPC pc S.length)] ++ program (askPC pc) S))

theorem dispatch_length (pc : ℕ) (S : Program) :
    (dispatchProgram pc S).length = 466 + 16*S.length := by
  simp only [dispatchProgram,List.length_append,List.length_cons,List.length_nil,local_length,
    program_length]
  omega

theorem stop_eq (pc : ℕ) (S : Program) :
    stopPC pc S.length = pc + (dispatchProgram pc S).length := by
  rw [dispatch_length,stopPC,endPC,askPC]
  omega

variable {pc o n q m : ℕ} {H S : Program} {s v : State}
  {active : Bool} {A : Basis m n}

theorem parts (site : At H pc (dispatchProgram pc S)) :
    H[pc]? = some (.jmpPos 227 (askPC pc)) ∧ At H (pc+1) (localProgram (pc+1)) ∧
    H[pc+21]? = some (.jmpPos 245 (stopPC pc S.length)) ∧
    At H (askPC pc) (program (askPC pc) S) := by
  unfold dispatchProgram at site
  have tail := site.right.right
  rw [local_length] at tail
  exact ⟨site.left 0 (by simp),site.right.left,tail.left 0 (by simp),tail.right⟩

/-- Both jumps use an eight-bit register address and write nothing. -/
theorem jump {r dest : ℕ} (hr : addressBits r = 8)
    (fetch : H[pc]? = some (.jmpPos r dest)) (a : Memory) :
    Address.Returns H pc a (if 0 < a r then dest else pc+1) a 1
      (9 + dest.size + bits (a r)) ∅ := by
  have step := Address.Returns.one (m := a) (E := ∅) fetch (by simp) (by simp)
    (by simp) (by simp [writeTarget])
  change Address.Returns H pc a (if 0 < a r then dest else pc+1) a 1
    (1 + addressBits r + dest.size + bits (a r)) ∅ at step
  rw [hr] at step
  exact step

def skipTicks (n : ℕ) (active : Bool) := 1 + (localTicks n active + 1)

def skipPrice (pc sz o n : ℕ) (active : Bool) :=
  (9 + (askPC pc).size) + (QueryRAM.charge (o+n) (pc+21) 0 (localTicks n active) +
    (9 + (stopPC pc sz).size + o.size))

theorem skip_le_price {sz : ℕ} : skipTicks n active ≤ skipPrice pc sz o n active := by
  have := Issued.charge_ge (o+n) (pc+21) 0 (localTicks n active)
  unfold skipTicks skipPrice
  omega

structure Skipped (H S : Program) (s v : State) (o n : ℕ) (active : Bool) : Prop where
  law : run H (skipTicks n active) s = PMF.pure v
  pc : v.pc = s.pc + (dispatchProgram s.pc S).length
  live : v.halted = false
  time : v.time ≤ s.time + skipPrice s.pc S.length o n active
  pre : WritePrefix H s (skipTicks n active) (localWrites o n)
  result : LocalResult o n active v.mem
  middle : ∃ x y, run H 1 s = PMF.pure x ∧ x.mem = s.mem ∧ x.pc = s.pc+1 ∧
    QueryRAM.Returned (DenomRAM.window (o+n) 0) H x y localText
      (localTicks n active) (localTicks n active) (localWrites o n) ∧
    run H 1 y = PMF.pure v ∧ v.mem = y.mem

theorem Skipped.segment (h : Skipped H S s v o n active) :
    Segment H s (skipPrice s.pc S.length o n active)
      (PMF.pure (Exit.mk (output n v.mem) v (skipTicks n active))) :=
  Flow.pure_segment h.law skip_le_price _

theorem Skipped.frame (h : Skipped H S s v o n active) :
    SameOutside (localWrites o n) s.mem v.mem :=
  h.pre.frame _ le_rfl _ (by rw [h.law]; simp)

theorem skip_placed (high : 258 ≤ o) (status : s.mem 220 = if active then 1 else 0)
    (off : s.mem 227 = 0) (rank : s.mem 231 = (n : ℤ)) (dest : s.mem 245 = (o : ℤ))
    (live : s.halted = false) (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ v, Skipped H S s v o n active := by
  obtain ⟨first,body,last,_⟩ := parts site
  obtain ⟨x,enter,pc,alive,mem,clock,wr⟩ :=
    (jump (by decide) first s.mem).exec s rfl rfl live
  rw [off,ite_eq_right (by decide)] at pc
  rw [off,show bits (0 : ℤ) = 0 from rfl,Nat.add_zero] at clock
  rw [← pc] at body
  let W := DenomRAM.window (o+n) 0
  obtain ⟨a,path,res⟩ := local_exact (W := W) high le_rfl
    (show x.mem 220 = if active then 1 else 0 by rw [mem,status])
    (show x.mem 231 = (n : ℤ) by rw [mem,rank]) (show x.mem 245 = (o : ℤ) by rw [mem,dest])
  obtain ⟨y,eq,next,running,span⟩ := path.steps x rfl
  subst a
  have mid := billed path local_clean alive body (span H alive body _ le_rfl).run le_rfl
  have atJump : y.pc = s.pc + 21 := by rw [next,local_size,pc]
  have ptr : y.mem 245 = (o : ℤ) := by
    rw [mid.frame 245 (by rw [mem_local]; omega),mem,dest]
  rw [← atJump] at last
  obtain ⟨v,leave,stop,runV,noWrite,elapsed,wr'⟩ :=
    (jump (by decide) last y.mem).exec y rfl rfl (running alive)
  rw [ite_eq_left (by omega : 0 < y.mem 245),stop_eq] at stop
  rw [ptr] at elapsed
  have time := mid.time
  rw [atJump] at time
  change y.time ≤ x.time + QueryRAM.charge (o+n) (s.pc+21) 0 (localTicks n active) at time
  change v.time = y.time + (9 + (stopPC s.pc S.length).size + o.size) at elapsed
  refine ⟨v,?_,stop,runV,?_,?_,by rw [noWrite]; exact res,
    x,y,enter,mem,pc,mid,leave,noWrite⟩
  · rw [skipTicks,run_add,enter,PMF.pure_bind,mid.resume,leave]
  · unfold skipPrice
    omega
  · exact writePrefix_append enter (writePrefix_mono wr (Finset.empty_subset _))
      (writePrefix_append mid.law mid.targets (writePrefix_mono wr' (Finset.empty_subset _)))

/-- Padding takes the false arm, including the compiler's control write. -/
theorem padding (high : 258 ≤ o) (plan : MovePlan.Output A q s.mem .padding)
    (rank : s.mem 231 = (n : ℤ)) (dest : s.mem 245 = (o : ℤ))
    (live : s.halted = false) (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ v, Skipped H S s v o n false ∧ v.mem 216 = 0 ∧ run H (6*n+16) s = PMF.pure v := by
  obtain ⟨v,h⟩ := skip_placed (active := false) high plan.1 plan.2 rank dest live site
  exact ⟨v,h,h.result.tag,by rw [show 6*n+16 = skipTicks n false by
    simp [skipTicks,localTicks,ClipRAM.zeroTicks]; omega]; exact h.law⟩

/-- A valid bin with a rejected pivot has the present-zero tag. -/
theorem rejected (high : 258 ≤ o) (plan : MovePlan.Output A q s.mem .rejected)
    (rank : s.mem 231 = (n : ℤ)) (dest : s.mem 245 = (o : ℤ))
    (live : s.halted = false) (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ v, Skipped H S s v o n true ∧ v.mem 216 = 1 ∧ run H (6*n+14) s = PMF.pure v := by
  obtain ⟨v,h⟩ := skip_placed (active := true) high plan.1 plan.2 rank dest live site
  exact ⟨v,h,h.result.tag,by rw [show 6*n+14 = skipTicks n true by
    simp [skipTicks,localTicks,ClipRAM.zeroTicks]; omega]; exact h.law⟩

end CVPRelease.IssuedClip
