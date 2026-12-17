import ExactCVP.ReleaseEndLeafResources

/-! # Width of every changed word, including indirect transfers -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run space deterministicState
  bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open PickRow (Prepared Bases)
open Chunks (Access indirect)
open GaussRAM (PriceTrace relocate)

/-- Read and write payloads are not covered by the compiler's pointer
bound. This extra predicate is proved below from the physical traces. -/
def FitsAccess (B : ℕ) : Option Access → Prop
  | none => True
  | some (.read _ z) | some (.write _ z) => bits z ≤ B

def Changed (P : Program) (s : State) (count B : ℕ) : Prop :=
  ∀ j ≤ count, ∀ u ∈ (run P j s).support, ∀ l,
    u.mem l = s.mem l ∨ bits (u.mem l) ≤ B

variable {W : Window} {P : Program} {s v u : State} {E : Finset ℕ}
    {n k B cells : ℕ} {t : Text}

theorem Changed.seq (first : Changed P s n B) (ret : run P n s = PMF.pure v)
    (next : Changed P v k B) : Changed P s (n+k) B := by
  intro j hj w hw l
  by_cases early : j ≤ n
  · exact first j early w hw l
  rw [← Nat.add_sub_of_le (by omega : n ≤ j),LinftySVP.Algorithm.run_add,ret,PMF.pure_bind] at hw
  rcases next (j-n) (by omega) w hw l with eq | small
  · rw [eq]
    exact first n le_rfl v (by rw [ret,PMF.mem_support_pure_iff]) l
  · exact .inr small

theorem changed_step {i : Instr} (bounds : InstructionBounds cells B s.mem i)
    (data : FitsAccess (2*B+1) (indirect s.mem (some i))) (l : ℕ) :
    (deterministicState s i).mem l = s.mem l ∨ bits ((deterministicState s i).mem l) ≤ 2*B+1 := by
  have upd (r : ℕ) (z : ℤ) (h : bits z ≤ 2*B+1) :
      (s.mem.update r z) l = s.mem l ∨ bits ((s.mem.update r z) l) ≤ 2*B+1 := by
    by_cases eq : l = r
    · exact .inr (by simpa [eq] using h)
    · exact .inl (by simp [Finsupp.update_apply,eq])
  cases i with
  | const r z => exact upd r z (bounds.2.trans (by omega))
  | add r a b => exact upd r _ ((bits_add_bound _ _ bounds.2.2.2.1 bounds.2.2.2.2).trans (by omega))
  | sub r a b => exact upd r _ ((bits_sub_bound _ _ bounds.2.2.2.1 bounds.2.2.2.2).trans (by omega))
  | mul r a b => exact upd r _ ((bits_mul_bound _ _).trans
      ((Nat.add_le_add bounds.2.2.2.1 bounds.2.2.2.2).trans (by omega)))
  | ediv r a b => exact upd r _ ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
      (bounds.2.2.2.1.trans (by omega)))
  | emod r a b =>
    apply upd r (s.mem a % s.mem b)
    by_cases zero : s.mem b = 0
    · rw [zero,Int.emod_zero]
      exact bounds.2.2.2.1.trans (by omega)
    have := Int.emod_nonneg (s.mem a) zero
    have := Int.emod_lt (s.mem a) zero
    exact (Nat.size_le_size (show (s.mem a % s.mem b).natAbs ≤ (s.mem b).natAbs by omega)).trans
      (bounds.2.2.2.2.trans (by omega))
  | load r p => exact upd r _ data
  | store p r => exact upd (s.mem p).toNat (s.mem r) data
  | jmpPos | randBit | halt => exact .inl rfl

theorem changed_of_transfers (h : PickRow.Return W t s v k E)
    (clean : coinFree (lowered t) = true)
    (code : At P s.pc (fragment ctl (lowered t) s.pc))
    (width : (W.env (s.pc+(lowered t).size)).width ≤ B)
    (moved : ∀ j < k, ∀ w ∈ (run P j s).support, FitsAccess (2*B+1) (indirect w.mem P[w.pc]?)) :
    Changed P s k (2*B+1) := by
  have span := h.placed P code _ le_rfl
  obtain ⟨q,ops,tr⟩ := WeighAll.trace_of_steps clean h.steps h.start code span.run
  have bound := span.prefix.mono le_rfl width
  intro j hj u hu l
  rw [tr.path j hj] at hu
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
  clear hu
  induction j with
  | zero => rw [tr.start]; exact .inl rfl
  | succ j ih =>
    have support := tr.support (show j ≤ k by omega)
    have live := MatVec.live_prefix span.run h.live (by omega) support
    have data := moved j hj _ support
    rw [tr.fetch j hj] at data
    have small := changed_step (bound j hj _ support live _ (tr.fetch j hj)) data l
    rw [tr.next j hj]
    rcases small with eq | small
    · rw [eq]
      exact ih (by omega)
    · exact .inr small

theorem schedule_bits {p q dst w : ℕ} {D : MatVec.Mat n n} {x : MatVec.Vec n}
    (hd : Edge.FitsTable w D) (hx : Edge.Fits w x)
    (wide : MatVec.sumWidth w n ≤ B) :
    ∀ a ∈ MatVec.schedule p q dst 1 D x, FitsAccess B a := by
  have one : w ≤ B := by unfold MatVec.sumWidth at wide; omega
  have no : FitsAccess B none := trivial
  rw [MatVec.schedule,List.forall_mem_append]
  refine ⟨by simp [no],Edge.loopLog_all no ?_ _ _⟩
  intro i
  rw [MatVec.rowLog,List.forall_mem_append,List.forall_mem_append,
    MatVec.dotLog,List.forall_mem_append]
  have put : FitsAccess B (some (.write (dst+i.val) (MatVec.product 1 D x i))) := by
    rw [MatVec.product,one_mul]
    exact (MatVec.image_bits hd hx i).trans wide
  refine ⟨by simp [no],⟨by simp [no],Edge.loopLog_all no ?_ _ _⟩,by simp [no,put]⟩
  intro j
  simp [MatVec.reads,FitsAccess,(hd i j).trans one,(hx j).trans one]

theorem empty_changed {dst : ℕ} (e : EmptyExecution P s v dst n) :
    Changed P s (emptyTicks n) (2*((emptyWindow dst n).env (s.pc+565)).width+1) := by
  apply changed_of_transfers e.paid.toReturn dispatch_clean e.paid.atPC le_rfl
  intro j hj w hw
  rcases e.stores j hj w hw with none | ⟨i,eq⟩
  · rw [none]; trivial
  · rw [eq]; exact Nat.zero_le _

#print axioms Changed.seq
#print axioms changed_of_transfers
#print axioms schedule_bits
#print axioms empty_changed

end CVPRelease.EndLeaf
