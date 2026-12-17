import ExactCVP.ReleaseEndLeafTransfers

/-! # Width of the copy register at the one indirect store of PickRow

The load into 25 is at offset 98. Only the address calculation at 99
may intervene before the store. No jump can enter 99 or 100 directly.
-/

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

private def valid (j : ℕ) (i : Instr) : Bool :=
  (if j = 98 then decide (i = .load 25 24) else true) &&
  (if j = 99 then decide (i = .add 24 22 20) else true) &&
  match i with
  | .store _ r => decide (r = 25 ∧ j = 100)
  | .jmpPos _ t => decide (t ≠ 99 ∧ t ≠ 100)
  | .halt => false
  | _ => true

private def checked : ℕ → Program → Bool
  | _, [] => true
  | j, i :: rest => valid j i && checked (j+1) rest

private theorem check_seq {j : ℕ} {a b : Text}
    (f : checked j (fragment ctl (lowered a) j) = true)
    (g : checked (j+(lowered a).size) (fragment ctl (lowered b) (j+(lowered a).size)) = true) :
    checked j (fragment ctl (lowered (.seq a b)) j) = true := by
  have append {C D : Program} {pc : ℕ} (left : checked pc C = true)
      (right : checked (pc+C.length) D = true) : checked pc (C++D) = true := by
    induction C generalizing pc with
    | nil => exact right
    | cons i rest ih =>
      rw [checked,Bool.and_eq_true] at left
      rw [List.cons_append,checked,Bool.and_eq_true]
      rw [List.length_cons,show pc+(rest.length+1) = pc+1+rest.length by omega] at right
      exact ⟨left.1,ih left.2 right⟩
  change checked j (fragment ctl (.seq (lowered a) (lowered b)) j) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  apply append f
  rw [LinftySVP.Algorithm.Structured.fragment_length]
  exact g

theorem copy_checked : checked 0 (CenterRAM.image PickRow.pickAndCopy) = true := by
  unfold CenterRAM.image PickRow.pickAndCopy
  apply check_seq
  · unfold PickTicket.pickText
    exact check_seq (by rfl) (by rfl)
  · rw [PickTicket.text_size]
    rfl

private theorem get_valid {j offset : ℕ} {C : Program} {i : Instr}
    (ok : checked offset C = true) (get : C[j]? = some i) : valid (offset+j) i = true := by
  induction C generalizing j offset with
  | nil => simp at get
  | cons op rest ih =>
    rw [checked,Bool.and_eq_true] at ok
    cases j with
    | zero => exact (Option.some.inj get) ▸ ok.1
    | succ j =>
      rw [show offset+j.succ = offset+1+j by omega]
      exact ih ok.2 get

variable {W : Window} {P : Program} {s u v : State} {B j n k count pc base : ℕ} {i : Instr}
    {a : Bases} {E : Finset ℕ}

private theorem fetch_valid
    (code : At P base (fragment ctl (lowered PickRow.pickAndCopy) base))
    (lo : base ≤ u.pc) (hi : u.pc < base+103) (fetch : P[u.pc]? = some i) :
    ∃ j op, u.pc = base+j ∧ i = relocate base op ∧ valid j op = true := by
  let C := CenterRAM.image PickRow.pickAndCopy
  have len : C.length = 103 := by
    rw [show C = fragment ctl (lowered PickRow.pickAndCopy) 0 from rfl,
      LinftySVP.Algorithm.Structured.fragment_length,PickRow.prefix_size]
  have idx : u.pc-base < C.length := by omega
  have get := List.getElem?_eq_getElem idx
  rw [CenterRAM.image_at] at code
  have there := (CenterRAM.relocated code get).1
  rw [Nat.add_sub_of_le lo] at there
  have ok := get_valid copy_checked get
  rw [Nat.zero_add] at ok
  exact ⟨_,_,(Nat.add_sub_of_le lo).symm,Option.some.inj (fetch.symm.trans there),ok⟩

private def Seed (base B : ℕ) (u : State) : Prop :=
  (u.pc = base+99 ∨ u.pc = base+100) → bits (u.mem 25) ≤ B

private theorem carry (loc : u.pc = base+pc) (ok : valid pc i = true)
    (load : ∀ d p, relocate base i = .load d p → bits (u.mem (u.mem p).toNat) ≤ B)
    (prior : Seed base B u) : Seed base B (deterministicState u (relocate base i)) := by
  intro enter
  simp only [valid,Bool.and_eq_true] at ok
  have pred : pc = 98 ∨ pc = 99 := by
    change ((relocate base i).exec u.pc u.mem).1 = base+99 ∨
      ((relocate base i).exec u.pc u.mem).1 = base+100 at enter
    cases i with
    | jmpPos r t =>
      have avoid : t ≠ 99 ∧ t ≠ 100 := of_decide_eq_true ok.2
      simp only [relocate,FasterSVP.RAM.Instr.exec] at enter
      split at enter <;> omega
    | halt => cases ok.2
    | _ => simp only [relocate,FasterSVP.RAM.Instr.exec] at enter; omega
  rcases pred with rfl | rfl
  · have eq : i = .load 25 24 := of_decide_eq_true ok.1.1
    subst i
    change bits ((u.mem.update 25 (u.mem (u.mem 24).toNat)) 25) ≤ B
    simpa using load 25 24 rfl
  · have eq : i = .add 24 22 20 := of_decide_eq_true ok.1.2
    subst i
    change bits ((u.mem.update 24 (u.mem 22+u.mem 20)) 25) ≤ B
    simpa [Finsupp.update_apply] using prior (.inl loc)

private theorem transfer (loc : u.pc = base+pc) (ok : valid pc i = true)
    (load : ∀ d p, relocate base i = .load d p → bits (u.mem (u.mem p).toNat) ≤ B)
    (prior : Seed base B u) : FitsAccess B (indirect u.mem (some (relocate base i))) := by
  cases i with
  | load d p => exact load d p rfl
  | store p r =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,rfl,rfl⟩ := ok
    exact prior (.inr loc)
  | _ => trivial

theorem copy_changed {reads : Ticket.Reads}
    (path : PickRow.Return W PickRow.pickAndCopy s v count E)
    (code : At P s.pc (fragment ctl (lowered PickRow.pickAndCopy) s.pc))
    (log : Ticket.Executed P E s count reads)
    (small : ∀ l z, (l,z) ∈ reads → bits z ≤ B)
    (width : (W.env (s.pc+103)).width ≤ B) :
    Changed P s count (2*B+1) := by
  have pay := path.charge PickRow.prefix_clean le_rfl le_rfl code
  obtain ⟨q,ops,tr,_⟩ := pay.trace
  have load (j : ℕ) (hj : j < count) (d p : ℕ) (eq : ops j = .load d p) :
      bits ((q j).mem ((q j).mem p).toNat) ≤ 2*B+1 := by
    have sup := tr.support hj.le
    have live := MatVec.live_prefix pay.returned pay.live hj.le sup
    have get := tr.fetch j hj
    rw [eq] at get
    exact (small _ _ ((log.loaded_iff _ _).mp
      ⟨j,hj,q j,sup,live,d,p,get,rfl,rfl⟩)).trans (by omega)
  have pos (j : ℕ) (hj : j < count) :
      ∃ l op, (q j).pc = s.pc+l ∧ ops j = relocate s.pc op ∧ valid l op = true := by
    obtain ⟨lo,hi⟩ := first_return pay hj (tr.support hj.le)
    rw [path.pc,PickRow.prefix_size] at hi
    exact fetch_valid code lo hi (tr.fetch j hj)
  have seeded (j : ℕ) (hj : j ≤ count) : Seed s.pc (2*B+1) (q j) := by
    induction j with
    | zero => rw [tr.start]; intro no; omega
    | succ j ih =>
      obtain ⟨l,op,loc,eq,ok⟩ := pos j hj
      rw [tr.next j hj,eq]
      exact carry loc ok (fun d p hit => load j hj d p (eq.trans hit)) (ih (by omega))
  apply changed_of_transfers path PickRow.prefix_clean code width
  intro j hj w hw
  rw [tr.path j hj.le] at hw
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hw
  obtain ⟨l,op,loc,eq,ok⟩ := pos j hj
  rw [tr.fetch j hj,eq]
  exact transfer loc ok (fun d p hit => load j hj d p (eq.trans hit)) (seeded j hj.le)

private theorem row_small {y : Fin n → ℤ} (small : ∀ i, bits (y i) ≤ B) (addr : ℕ)
    (j : ℕ) (hj : j ≤ n) (l : ℕ) (z : ℤ) (hit : (l,z) ∈ PickRow.rowReads addr y j hj) :
    bits z ≤ B := by
  induction j with
  | zero => cases hit
  | succ j ih =>
    rw [PickRow.rowReads,List.mem_cons] at hit
    rcases hit with hit | hit
    · rw [show z = y ⟨j,hj⟩ from congrArg Prod.snd hit]
      exact small _
    · exact ih _ hit

theorem reads_small {s last : ℕ} {x : PickRow.Batch n k s last}
    (b : PickRow.Layout W a n k x.xs.length (x.first+last)) (g : PickRow.Bounds W x)
    (l : ℕ) (z : ℤ) (hit : (l,z) ∈ x.reads a) : bits z ≤ (W.env 0).width := by
  rw [PickRow.Batch.reads_eq,List.mem_append] at hit
  rcases hit with pick | copy
  · have h := PickTicket.reads_bits (b.pick g) pick
    simpa only [Window.env,Nat.max_zero] using h
  · exact row_small g.small _ _ _ _ _ copy

#print axioms copy_checked
#print axioms copy_changed
#print axioms reads_small

end CVPRelease.EndLeaf
