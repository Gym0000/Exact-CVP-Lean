import ExactCVP.ReleaseOrderFrameCompose

/-!
# Physical link and slot accesses

The observer sees the actual opcode fetched in the host program. All
indices below count from zero in the corresponding fragment.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Chunks (Access indirect blockLog)
open Spill (Reg)

variable {W : Window} {os : Ops} {m : Memory} {H : Program} {s t z : State}
  {F f k : ℕ} {E : Finset ℕ} {q : Pass} {event : Option Access}

theorem no_random (safe : safeBlock W os m) :
    ∀ op ∈ os, ∀ d, op.lower bank 0 ≠ .fairBit d := by
  induction os generalizing m with
  | nil => simp
  | cons op os ih => exact List.forall_mem_cons.mpr ⟨safe.1, ih safe.2.2⟩

theorem log_length (os : Ops) (m : Memory) : (blockLog os m).length = os.length := by
  induction os generalizing m with
  | nil => rfl
  | cons op os ih => simp only [blockLog, List.length_cons, ih]

theorem Execution.observe (e : Execution H os m f E s t)
    (entry : (blockLog os s.mem)[k]? = some event) (seen : z ∈ (run H k s).support) :
    indirect z.mem H[z.pc]? = event := by
  have loc : At H s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [fixed]
    exact e.site
  obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp entry
  exact (Chunks.follows_block os (no_random e.check.safe) e.start loc _ len z seen).trans eq

theorem link_store (e : Execution H startOps m f E s t)
    (seen : z ∈ (run H 1 s).support) :
    indirect z.mem H[z.pc]? = some (.write 257 (s.mem 129)) := by
  refine e.observe ?_ seen
  change some (indirect (s.mem.update 20 257) (some (.store 20 129))) = _
  simp [indirect, Finsupp.update_apply]

theorem link_load (e : Execution H (returnOps q) m f E s t)
    (seen : z ∈ (run H 1 s).support) :
    indirect z.mem H[z.pc]? = some (.read 257 (s.mem 257)) := by
  refine e.observe ?_ seen
  change some (indirect (s.mem.update 20 257) (some (.load 222 20))) = _
  simp [indirect, Finsupp.update_apply]

theorem spill_access {d : Spill.Direction} {rs : List Reg} {i j : ℕ} {l r : Ops}
    (e : Execution H (l ++ (Spill.ops d baseReg k rs ++ r)) m f E s t)
    (valid : Spill.Valid baseReg rs) (high : 265 ≤ F)
    (ptr : evalBlock l s.mem 222 = (F : ℤ))
    (hi : i < rs.length) (hj : j < 3)
    (seen : z ∈ (run H (l.length+(3*i+j)) s).support) :
    indirect z.mem H[z.pc]? =
      if j = 2 then some (Spill.access d (F+k+i)
        (evalBlock l s.mem (Spill.src d rs[i] (F+k+i)))) else none := by
  refine e.observe ?_ seen
  rw [Spill.log_append, List.getElem?_append_right (by rw [log_length]; omega),
    log_length, Nat.add_sub_cancel_left, Spill.log_append,
    List.getElem?_append_left (by rw [log_length, Spill.ops_length]; omega)]
  exact Spill.log_at valid (by omega : 258 ≤ F) ptr d k hi hj

theorem save_access (e : Execution H startOps m f E s t)
    (h : Entry F s.mem) (i : ℕ) (hi : i < caller.length)
    (seen : z ∈ (run H (3+(3*i+2)) s).support) :
    indirect z.mem H[z.pc]? = some (.write (F+4+i) (s.mem caller[i].val)) := by
  obtain ⟨u, c, _, ptr⟩ := link_checked (W := window m F) h.high le_rfl h.ptr
  have base : evalBlock linkOps s.mem 222 = (F : ℤ) := c.out.symm ▸ ptr
  have member := caller_index i hi
  unfold Caller at member
  have a := spill_access (l := linkOps) (r := bumpOps) (k := 4) (d := .save)
    e caller_valid h.high base hi (by decide : 2 < 3) seen
  change indirect z.mem H[z.pc]? = some (.write _ (evalBlock linkOps s.mem caller[i].val)) at a
  rw [c.out, c.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)] at a
  exact a

theorem field_access (e : Execution H (returnOps q) m f E s t)
    (st : Stack F m s.mem) (i : ℕ) (hi : i < 2)
    (seen : z ∈ (run H (2+(3*i+2)) s).support) :
    indirect z.mem H[z.pc]? = some (.write (F+offset q+i) (s.mem (183+i))) := by
  obtain ⟨u, c, ptr⟩ := recover_checked (W := window m F) st.high le_rfl st.link
  have base : evalBlock recoverOps s.mem 222 = (F : ℤ) := c.out.symm ▸ ptr
  have a := spill_access (l := recoverOps)
    (r := Spill.ops .restore baseReg 4 caller ++ forwardOps q) (k := offset q) (d := .save)
    e fields_valid st.high base (i := i) hi (by decide : 2 < 3) seen
  change indirect z.mem H[z.pc]? = some (.write _ (evalBlock recoverOps s.mem fields[i].val)) at a
  have reg : fields[i].val = 183+i := by interval_cases i <;> rfl
  rw [reg, c.out, c.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)] at a
  exact a

theorem reload_access {p w n : ℕ} {a : Memory} {x : Option (Spec.Coeff n)}
    (e : Execution H (returnOps q) m f E s t)
    (r : Ready F p m a) (h : Completed p f w a s.mem x)
    (i : ℕ) (hi : i < caller.length)
    (seen : z ∈ (run H (8+(3*i+2)) s).support) :
    indirect z.mem H[z.pc]? = some (.read (F+4+i) (m caller[i].val)) := by
  let l := recoverOps ++ Spill.ops .save baseReg (offset q) fields
  obtain ⟨u, c, st, ptr, _⟩ := publish_checked q (h.stack r) (r.room.trans h.growth) h
  have base : evalBlock l s.mem 222 = (F : ℤ) := c.out.symm ▸ ptr
  rw [returnOps, ← List.append_assoc] at e
  have a := spill_access (l := l) (r := forwardOps q) (k := 4) (d := .restore)
    e caller_valid r.high base hi (by decide : 2 < 3) seen
  change indirect z.mem H[z.pc]? = some (.read _ (evalBlock l s.mem (F+4+i))) at a
  unfold l at a
  rw [c.out, st.saved i hi] at a
  exact a

#print axioms no_random
#print axioms log_length
#print axioms Execution.observe
#print axioms link_store
#print axioms link_load
#print axioms spill_access
#print axioms save_access
#print axioms field_access
#print axioms reload_access

end CVPRelease.OrderFrame
