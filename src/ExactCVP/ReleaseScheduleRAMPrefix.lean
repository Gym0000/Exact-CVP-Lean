import ExactCVP.ReleaseScheduleRAMDirect

/-! # The physical PC and written word widths at every proper prefix -/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.WordRAM.Compiler (InstructionBounds)

variable {H : Program} {s t z : State} {os : Ops} {B n j : ℕ} {E : Finset ℕ}

private theorem update_bound {m : Memory} {d : ℕ} {x : ℤ} {w : ℕ} (hx : bits x ≤ w) :
    ∀ k, (m.update d x) k = m k ∨ bits ((m.update d x) k) ≤ w := by
  intro k
  rw [Finsupp.update_apply]
  split
  · exact .inr hx
  · exact .inl rfl

private theorem direct_step {op : Instr} (ok : direct op = true)
    (fit : InstructionBounds 258 (B+11) z.mem op) :
    (deterministicState z op).pc = z.pc + 1 ∧
    ∀ k, (deterministicState z op).mem k = z.mem k ∨
      bits ((deterministicState z op).mem k) ≤ 2*(B+11) := by
  cases op with
  | const d x => exact ⟨rfl,update_bound (fit.2.trans (by omega))⟩
  | add d a b =>
    have h := bits_add_bound _ _ fit.2.2.2.1 fit.2.2.2.2
    exact ⟨rfl,update_bound (h.trans (by omega))⟩
  | sub d a b =>
    have h := bits_sub_bound _ _ fit.2.2.2.1 fit.2.2.2.2
    exact ⟨rfl,update_bound (h.trans (by omega))⟩
  | mul d a b =>
    have h := (bits_mul_bound _ _).trans (Nat.add_le_add fit.2.2.2.1 fit.2.2.2.2)
    exact ⟨rfl,update_bound (h.trans (by omega))⟩
  | ediv d a b =>
    have h : bits (z.mem a / z.mem b) ≤ bits (z.mem a) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact ⟨rfl,update_bound ((h.trans fit.2.2.2.1).trans (by omega))⟩
  | emod d a b =>
    have h := (bits_emod_bound _ _).trans (Nat.add_le_add fit.2.2.2.1 fit.2.2.2.2)
    exact ⟨rfl,update_bound (h.trans (by omega))⟩
  | _ => contradiction

theorem block_length (ops : Ops) (pc : ℕ) : (code (block ops) pc).length = ops.length := by
  rw [code_length]
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change 1 + (lowered (block ops)).size = ops.length+1
    rw [ih,Nat.add_comm]

/-- A prefix ends deterministically at the exact next offset. Any word
changed from the incoming memory has at most twice the operand bit ceiling.
This permits arbitrary pre-existing words even inside the scratch bank. -/
theorem Return.at_tick (r : Return H os B n E s t)
    (which : os = prologueOps ∨ os = headerOps ∨ os = epilogueOps) (hj : j ≤ n) :
    ∃ z, run H j s = PMF.pure z ∧ z.pc = s.pc+j ∧ z.halted = false ∧
      z.time ≤ t.time ∧ SameOutside E s.mem z.mem ∧
      ∀ k, z.mem k = s.mem k ∨ bits (z.mem k) ≤ 2*(B+11) := by
  have ok : (code (block os) s.pc).all direct = true := by
    obtain ⟨p,q,e⟩ := all_direct s.pc s.pc s.pc
    rcases which with rfl | rfl | rfl
    · exact p
    · exact q
    · exact e
  have pure : ∃ z, run H j s = PMF.pure z ∧ z.pc = s.pc+j ∧
      ∀ k, z.mem k = s.mem k ∨ bits (z.mem k) ≤ 2*(B+11) := by
    induction j with
    | zero => exact ⟨s,rfl,rfl,fun _ => .inl rfl⟩
    | succ j ih =>
      obtain ⟨z,path,pc,words⟩ := ih (Nat.le_of_succ_le hj)
      have seen : z ∈ (run H j s).support := by rw [path,PMF.mem_support_pure_iff]
      have live := (Dock.before_return r.run_eq r.live (Nat.le_of_succ_le hj) seen).1
      have fit : j < (code (block os) s.pc).length := by rw [block_length,r.len]; exact hj
      let op := (code (block os) s.pc)[j]
      have fetch : H[z.pc]? = some op := by rw [pc,r.site _ fit,List.getElem?_eq_getElem fit]
      have directOp := List.all_eq_true.mp ok op (List.getElem_mem fit)
      have bounds := r.bounds j hj z seen live op fetch
      have law := step_deterministic H z op live fetch
        (fun e => Bool.false_ne_true (e ▸ directOp : direct .halt = true))
        (fun d e => Bool.false_ne_true (e ▸ directOp : direct (.randBit d) = true))
      obtain ⟨stepPC,effect⟩ := direct_step directOp bounds
      refine ⟨deterministicState z op,?_,?_,?_⟩
      · rw [run_add,path,PMF.pure_bind,run_one,law]
      · rw [stepPC,pc,Nat.add_assoc]
      · intro k
        rcases effect k with eq | small
        · rw [eq]
          exact words k
        · exact .inr small
  obtain ⟨z,path,pc,words⟩ := pure
  have seen : z ∈ (run H j s).support := by rw [path,PMF.mem_support_pure_iff]
  obtain ⟨live,early⟩ := Dock.before_return r.run_eq r.live hj seen
  exact ⟨z,path,pc,live,early,r.prefix_frame hj seen,words⟩

#print axioms Return.at_tick

end CVPRelease.ScheduleRAM
