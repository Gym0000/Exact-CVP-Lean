import ExactCVP.ReleaseRootReturnPrepare

/-! # Fetch and both operands of the final three copies -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

open LinftySVP.Algorithm (Instr step_deterministic deterministicState run_one)
open LinftySVP.Algorithm.Structured (Deterministic)

variable {m n H B F : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {P : Program} {s z u : State} {v a : Memory}
variable {j w : ℕ} {W : Window} {os : Ops} {E : Finset ℕ}

theorem block_at (ok : safeBlock W os s.mem) (live : s.halted = false)
    (here : At P s.pc (fragment ctl (lowered (block os)) s.pc))
    (le : j ≤ os.length) : ∃ x, run P j s = PMF.pure x ∧ x.pc = s.pc+j ∧ x.halted = false := by
  induction j generalizing os s with
  | zero => exact ⟨s,rfl,rfl,live⟩
  | succ j ih =>
    cases os with
    | nil => simp at le
    | cons op os =>
      let c := Deterministic.atom ctl (op.lower bank 0) ok.1
      have first : run P 1 s = PMF.pure (c.result s) := c.correct P s live here.first
      obtain ⟨x,law,pc,go⟩ := ih (s:=c.result s) ok.2.2 (c.result_running s live)
        here.second (Nat.le_of_succ_le_succ le)
      change x.pc = s.pc+1+j at pc
      exact ⟨x,by rw [Nat.add_comm j 1,run_add,first,PMF.pure_bind,law],by omega,go⟩

theorem Paid.fetch (h : Paid P H w os E s z) (lt : j < 46) (seen : u ∈ (run P j s).support) :
    u.halted = false ∧ u.pc = s.pc+j ∧ P[u.pc]? = (image os)[j]? := by
  have site : At P s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [fixed]
    exact h.site
  obtain ⟨x,law,pc,live⟩ := block_at (j:=j) h.cert.safe h.start site (by rw [h.len]; omega)
  rw [law,PMF.mem_support_pure_iff] at seen
  subst u
  exact ⟨live,pc,by rw [pc]; exact h.site j (by
    change j < (ScheduleRAM.code (block os) 0).length
    rw [ScheduleRAM.block_length,h.len]
    exact lt)⟩

theorem zero_step (h : Paid P H w loadOps loadWrites s z)
    (lt : j < 46) {op : Instr} (eq : reload[j]? = some op)
    (halt : op ≠ .halt) (rand : ∀ d, op ≠ .randBit d)
    (zero : ∀ x ∈ (run P j s).support, (deterministicState x op).mem 20 = 0) :
    ∀ x ∈ (run P (j+1) s).support, x.mem 20 = 0 := by
  intro x seen
  rw [run_add] at seen
  obtain ⟨a,ha,hx⟩ := (PMF.mem_support_bind_iff ..).mp seen
  obtain ⟨live,_,fetch⟩ := h.fetch lt ha
  rw [run_one,step_deterministic P a op live (fetch.trans eq) halt rand,
    PMF.mem_support_pure_iff] at hx
  exact hx.symm ▸ zero a ha

structure Read (P : Program) (s : State) (j dst src : ℕ) (v : ℤ) : Prop where
  fetch : ∀ u ∈ (run P j s).support, u.pc = s.pc+j ∧ u.halted = false ∧
    P[u.pc]? = some (.add dst src 20) ∧ u.mem src = v ∧ u.mem 20 = 0

theorem read_at (h : Paid P H w loadOps loadWrites s z)
    {dst src : ℕ} {v : ℤ} (lt : j < 46)
    (fetch : reload[j]? = some (.add dst src 20)) (away : src < 120) (ne : src ≠ 20)
    (val : s.mem src = v) (zero : ∀ x ∈ (run P j s).support, x.mem 20 = 0) :
    Read P s j dst src v := by
  constructor
  intro a ha
  obtain ⟨live,pc,eq⟩ := h.fetch lt ha
  exact ⟨pc,live,eq.trans fetch,(h.frame lt.le ha src (by rw [mem_load]; omega)).trans val,
    zero a ha⟩

theorem Prepared.reads (q : Prepared D H B F raw P s z) :
    Read P s 43 127 118 (B:ℤ) ∧ Read P s 44 128 117 (raw.length:ℤ) ∧ Read P s 45 129 113 (F:ℤ) := by
  have first := zero_step q.paid (by decide : 42 < 46) (op:=.const 20 0) rfl
    (by decide) (by intro d h; cases h) (fun x _ => by
      change (x.mem.update 20 0) 20 = 0
      simp)
  have second := zero_step q.paid (by decide : 43 < 46) (op:=.add 127 118 20) rfl
    (by decide) (by intro d h; cases h) (fun x hx => by
      change (x.mem.update 127 (x.mem 118 + x.mem 20)) 20 = 0
      simp [Finsupp.update_apply,first x hx])
  have third := zero_step q.paid (by decide : 44 < 46) (op:=.add 128 117 20) rfl
    (by decide) (by intro d h; cases h) (fun x hx => by
      change (x.mem.update 128 (x.mem 117 + x.mem 20)) 20 = 0
      simp [Finsupp.update_apply,second x hx])
  exact ⟨read_at q.paid (by decide) rfl (by decide) (by decide) q.back.ptr first,
    read_at q.paid (by decide) rfl (by decide) (by decide) q.back.count second,
    read_at q.paid (by decide) rfl (by decide) (by decide) q.back.free third⟩

#print axioms Paid.fetch
#print axioms Prepared.reads

end CVPRelease.RootReturn
