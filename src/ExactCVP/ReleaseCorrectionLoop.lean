import ExactCVP.ReleaseCorrSpace
import ExactCVP.ReleaseCorrPass
import ExactCVP.ReleaseMoveReserve

/-! # Forward correction from the uninitialized workspace to dense survivors -/
namespace CVPRelease.CorrectionLoop
open LinftySVP.Algorithm (State Program run addressBits)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (budget Checked Return window wide)
open FlagImage (Local)
open Spec (Basis Coeff)
open CorrSpace (Plan Entry)
open scoped RSA.Machine.Primitives

def save : Ops := [.const r[20] 0, .add r[135] r[111] r[20]]
def program (pc : ℕ) := CorrSpace.spaceProgram pc ++
  (ScheduleRAM.code (block save) (pc+66) ++ CorrPass.program (pc+68))

theorem length (pc : ℕ) : (program pc).length = 302 := by
  rw [program,List.length_append,List.length_append,CorrSpace.length,CorrPass.program_length]
  rfl

variable {m n f : ℕ} {s z : State} {H : Program} {B : Basis m n} {t : Fin m → ℚ}
    {us xs : List (Coeff n)} {p : Plan}

theorem backup (ptr : s.mem 111 = (f:ℤ)) (live : s.halted = false)
    (here : Guest.Placed H s.pc (ScheduleRAM.code (block save) s.pc)) :
    ∃ z, Return H save f.size 2 {20,135} s z ∧ z.mem 135 = (f:ℤ) := by
  have safe : safeBlock (window f.size) save s.mem := by
    simp [save,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,ptr,wide (x:=f) le_rfl]
    simp [window]
  have stores : writesIn {20,135} save s.mem := by
    simp [save,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  have ok : Checked f.size save s.mem (evalBlock save s.mem) {20,135} := ⟨safe,stores,rfl⟩
  obtain ⟨z,r,eq⟩ := ok.placed (n:=2) rfl rfl (by decide) rfl live here
  exact ⟨z,r,by simp [eq,save,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
    Finsupp.update_apply,ptr]⟩

def price (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us xs : List (Coeff n)) (pc : ℕ) :=
  CorrSpace.wireBudget p B t us xs.length pc + (budget 2 (p.stop m n us.length xs.length).size).time +
  CorrPass.budget (p.config m n us.length xs.length) B t us xs (pc+68)

theorem execute (h : Entry p B t us xs s.mem) (clean : Guest.Clean p.free s.mem)
    (live : s.halted = false) (site : Guest.Placed H s.pc (program s.pc)) :
    let ys := CleanList.survivors B t us xs p.cap
    let f := p.stop m n us.length xs.length
    ∃ z, Local H s z (price p B t us xs s.pc) ∧ z.pc = s.pc+302 ∧
      z.mem 135 = (f:ℤ) ∧ z.mem 102 = (p.free:ℤ) ∧ z.mem 107 = (ys.length:ℤ) ∧
      CorrBatch.Rows z.mem p.free ys ∧ Guest.Clean f z.mem ∧
      (∀ i, 258 ≤ i → i < p.free → z.mem i = s.mem i) ∧
      (∀ i, 120 ≤ i → i ≤ 255 → i ≠ 135 → z.mem i = s.mem i) := by
  intro ys f
  unfold program at site
  obtain ⟨v,r⟩ := CorrSpace.space_placed h live (Compile.placed_left site)
  have loc : v.pc = s.pc+66 := r.pc
  have more := Compile.placed_right site
  rw [CorrSpace.length,← loc] at more
  obtain ⟨w,hold,ptr⟩ := backup r.output.extra.next r.live (Compile.placed_left more)
  have last := Compile.placed_right more
  have eq : w.pc = s.pc+68 := by rw [hold.next,loc]
  rw [show (ScheduleRAM.code (block save) v.pc).length = 2 from rfl,← hold.next,← eq] at last
  let cfg := p.config m n us.length xs.length
  have low := h.bounds.high
  have order := p.order m n us.length xs.length
  have upper (i : ℕ) (lo : 257 ≤ i) : w.mem i = v.mem i := hold.frame _ (by simp; omega)
  have initial := r.output.raw
  have arr := initial.space.bounds
  have pass : CorrPass.Entry cfg B t us xs p.roots p.free w.mem := by
    refine ⟨⟨?_,initial.space,?_,?_,?_⟩,⟨?_,?_,?_⟩,r.output.buffers,?_⟩
    · have regs := initial.ports
      constructor <;> rw [hold.frame _ (by decide)]
      all_goals first | exact regs.rows | exact regs.cols | exact regs.base | exact regs.matrix | exact regs.target | exact regs.moves | exact regs.number | exact regs.budget
    · intro i j;exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.matrix i j)
    · intro i;exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.target i)
    · intro i x hi j
      exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.moves i x hi j)
    · exact (hold.frame _ (by decide)).trans r.output.extra.input
    · exact (hold.frame _ (by decide)).trans r.output.extra.count
    · exact (hold.frame _ (by decide)).trans r.output.extra.output
    · intro i x hi j
      have := h.bounds.roots
      exact (upper _ (by omega)).trans (r.output.rows i x hi j)
  obtain ⟨y,u,z,k,call⟩ := CorrPass.run_pass last hold.live pass
  have kept := call.retained le_rfl call.supported
  have hv : v ∈ (run H (CorrSpace.ticks m n us.length) s).support := by rw [r.law]; simp
  have first : Local H s v (CorrSpace.wireBudget p B t us xs.length s.pc) :=
    ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks hv r.live).trans (CorrSpace.wire_time r)),
      r.law⟩,CorrSpace.wire_time r,r.live⟩
  have second : Local H v w (budget 2 f.size).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),hold.run_eq⟩,hold.paid,hold.live⟩
  have act : Local H w z (CorrPass.budget cfg B t us xs w.pc) :=
    ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks call.supported call.live).trans call.paid),
      call.law⟩,call.paid,call.live⟩
  rw [hold.next,loc] at act
  refine ⟨z,(first.join second).join act,by rw [call.pc,hold.next,loc],
    (kept.bank _ (by decide) (by decide)).trans ptr,?_,call.dense.1,call.dense.2.2.1,?_,?_,?_⟩
  · exact (call.batch.fixed le_rfl call.batch.supported).2.1.output
  · have endAt : cfg.moveBase ≤ f := Nat.le_add_right ..
    apply call.clean_tail endAt _ le_rfl call.supported
    intro j hj
    exact (upper _ (by unfold f at hj; omega)).trans (CorrSpace.clean_tail r clean j hj)
  · intro j hj hi
    exact (kept.gap _ (by omega) (hi.trans_le order.1) (.inl hi)).trans
      ((upper _ (by omega)).trans ((h.bounds.protected r.frame).prior _ (by omega) hi))
  · intro j lo hi ne
    exact (kept.bank _ (by omega) (by omega)).trans ((hold.frame j (by simp;omega)).trans
      (r.frame j (by rw [CorrSpace.mem_writes];omega)))

#print axioms program
#print axioms execute
end CVPRelease.CorrectionLoop
