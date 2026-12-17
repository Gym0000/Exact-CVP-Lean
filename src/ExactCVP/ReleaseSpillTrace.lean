import ExactCVP.ReleaseSpillPlaced

/-!
# Actual indirect accesses in list order

The observation at tick 3i+2 records the effective address and signed word
seen by the caller's fetched instruction. The two preceding ticks perform
no indirect access. The observer is used only in the proofs.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access indirect blockLog follows_block)

variable {d : Direction} {h r : Reg} {rs : List Reg} {p k i j w : ℕ}
  {m : Memory} {H : Program} {s t z : State}

def access (d : Direction) (a : ℕ) (x : ℤ) : Access :=
  match d with
  | .save => .write a x
  | .restore => .read a x

theorem log_append (os xs : Ops) (m : Memory) :
    blockLog (os ++ xs) m = blockLog os m ++ blockLog xs (evalBlock os m) := by
  induction os generalizing m with
  | nil => rfl
  | cons op os ih => simp only [List.cons_append, blockLog, evalBlock, ih]

theorem piece_log (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (ne : r.val ≠ (scratch h).val) (d : Direction) (k : ℕ) :
    blockLog (piece d h r k) m = [none, none, some (access d (p+k) (m (src d r (p+k))))] := by
  have hp := ptr_ne h
  have sep : p+k ≠ (scratch h).val := by omega
  have addr : ((p : ℤ)+k).toNat = p+k := by omega
  cases d <;> simp [piece, transfer, blockLog, Named.Op.lower, Op.instruction, Op.eval,
    indirect, Finsupp.update_apply, hp, ptr, addr, ne, sep, access, src]

/-- The block's next iteration can read both the base and every later
source directly from its own entry memory. -/
theorem head_effect (ok : Valid h (r :: rs)) (high : 258 ≤ p)
    (ptr : m h.val = (p : ℤ)) (d : Direction) (k : ℕ) :
    let y := evalBlock (piece d h r k) m
    y h.val = (p : ℤ) ∧ ∀ i (hi : i < rs.length),
      y (src d rs[i] (p+(k+1)+i)) = m (src d rs[i] (p+k+(i+1))) := by
  have fr := evalBlock_frame (piece_writes ptr d r k)
  have lo : 258 ≤ p+k := by omega
  exact ⟨(ok.next_ptr lo fr).trans ptr, fun _ hi => ok.tail_read lo fr hi⟩

theorem log_at (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (d : Direction) (k : ℕ) (hi : i < rs.length) (hj : j < 3) :
    (blockLog (ops d h k rs) m)[3*i+j]? =
      some (if j = 2 then some (access d (p+k+i) (m (src d rs[i] (p+k+i)))) else none) := by
  induction rs generalizing i k m with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons r rs ih =>
    rw [ops, log_append, piece_log high ptr (ok.ne List.mem_cons_self)]
    cases i with
    | zero =>
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl <;> rfl
    | succ i =>
      have lt : i < rs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨base, rest⟩ := head_effect ok high ptr d k
      have next := ih ok.tail base (k+1) lt
      rw [rest i lt, show p+(k+1)+i = p+k+(i+1) by omega] at next
      rw [show 3*i.succ+j = 3*i+j+3 by omega, List.getElem_cons_succ]
      simpa only [List.cons_append, List.nil_append, List.getElem?_cons_succ] using next

theorem no_random (d : Direction) (h : Reg) (rs : List Reg) (k : ℕ) :
    ∀ op ∈ ops d h k rs, ∀ a, op.lower bank 0 ≠ .fairBit a := by
  induction rs generalizing k with
  | nil => simp [ops]
  | cons r rs ih =>
    rw [ops, List.forall_mem_append]
    exact ⟨by cases d <;> simp [piece, transfer, Named.Op.lower], ih (k+1)⟩

theorem Return.access_at (q : Return H d h p rs w s t) (hi : i < rs.length)
    (hj : j < 3) (seen : z ∈ (run H (3*i+j) s).support) :
    indirect z.mem H[z.pc]? =
      if j = 2 then some (access d (p+i) (s.mem (src d rs[i] (p+i)))) else none := by
  have loc : At H s.pc (fragment ctl (lowered (text d h rs)) s.pc) := by
    rw [fixed]
    exact q.site
  have obs := follows_block _ (no_random d h rs 0) q.start loc
  have log := log_at q.valid q.high q.input d 0 hi hj
  obtain ⟨len, entry⟩ := List.getElem?_eq_some_iff.mp log
  exact (obs _ len z seen).trans entry

theorem Return.store_at (q : Return H .save h p rs w s t) (hi : i < rs.length)
    (seen : z ∈ (run H (3*i+2) s).support) :
    indirect z.mem H[z.pc]? = some (.write (p+i) (s.mem rs[i].val)) :=
  q.access_at hi (by decide : 2 < 3) seen

theorem Return.load_at (q : Return H .restore h p rs w s t) (hi : i < rs.length)
    (seen : z ∈ (run H (3*i+2) s).support) :
    indirect z.mem H[z.pc]? = some (.read (p+i) (s.mem (p+i))) :=
  q.access_at hi (by decide : 2 < 3) seen

#print axioms Return.access_at
#print axioms Return.store_at
#print axioms Return.load_at

end CVPRelease.Spill
