import ExactCVP.ReleaseAuxFinishAccess
import ExactCVP.ReleaseAuxFinishCost

/-! Linking the two logs on a complete supported branch. The exact
selection clock is charged on that branch's own raw list and cursor.
Downstream callers can index by the count and pointer in RAM. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open CVPRelease.Flow (Exit)
open ForestLoop (Kernel donePC)
open Front (Bits)
open Chunks (Access Follows indirect)
open TableRows (score row)

variable {P : Program} {s a u z : State} {t : Batch} {m l i F step unit W B : ℕ}
    {body : Kernel} {D : Problem m t.n} {sample : Bits B → t.Row}
    {μ ν : PMF (Exit (List t.Row))}

/-- At tick 3*j+2 the address and the *actual* payload are observed in
the operand memory of the fetched instruction. -/
def TransfersAt (P : Program) (a : State) (op : ℕ → Access) : Prop :=
  ∀ j < 8, ∀ v ∈ (run P (j*3+2) a).support, indirect v.mem P[v.pc]? = some (op j)

theorem transfers_at {f : ℕ → Access} {extraLog : Edge.Log}
    (obs : Follows P a (journal f 8 ++ extraLog)) : TransfersAt P a f := by
  intro j hj v hv
  have lt : j*3+2 < (journal f 8).length := by rw [journal_length];omega
  have hit := obs (j*3+2) (by rw [List.length_append]; omega) v hv
  rw [List.getElem_append_left lt] at hit
  have eq := journal_at (f := f) hj
  rw [List.getElem?_eq_getElem lt] at eq
  exact hit.trans (Option.some.inj eq)

theorem Launch.round_trip (h : Launch P body t D F i step unit W sample s a u μ ν)
    (input : Input D F i s.mem) (live : s.halted = false)
    (site : At P s.pc (fullProgram body s.pc)) :
    TransfersAt P s (fun j => .write (F+j) (s.mem (140+j))) ∧
    ∀ y ∈ (ν.map (Exit.after (bootTicks F t.n i D.c.n₀))).support,
      ∃ x ∈ μ.support, ∃ b j,
        x.state ∈ (run P (bootTicks F t.n i D.c.n₀ + x.ticks) s).support ∧
        y.ticks = bootTicks F t.n i D.c.n₀ + (x.ticks + (24+j)) ∧
        TransfersAt P x.state (fun j => .read (F+j) (s.mem (140+j))) ∧
        (∀ k < 8, b.mem (140+k) = s.mem (140+k)) ∧
        Execution P t D x.value x.state b y.state j ∧
        x.value = AppendRoots.readback t.n y.state.mem ∧ y.value = D.select x.value ∧
        y.state.time ≤ s.time + (bootClock F s.pc t.n i (D.width []) D.c.n₀ +
          ForestLoop.cost t step unit (s.pc+121) body +
          clock (cursor x.state) x.state.pc m t.n x.value.length (D.width x.value)) ∧
        (∀ k ≤ 24+j, ∀ v ∈ (run P k x.state).support, Kept F s.mem v.mem) := by
  unfold fullProgram at site
  have front := (save_boundary input live site.left.first).1
  refine ⟨transfers_at front,?_⟩
  intro y hy
  obtain ⟨x,hx,b,j,ticks,mem,entry,e,value,raw,_,_⟩ := h.split hy
  have loc := site.right
  rw [boot_length] at loc
  unfold loopProgram at loc
  have last := loc.right
  rw [ForestLoop.length,← entry.1] at last
  have reads := restore_reads entry.2 last
  rw [h.base,Nat.add_sub_cancel] at reads
  have obs : TransfersAt P x.state (fun j => .read (F+j) (x.state.mem (F+j))) :=
    transfers_at (extraLog := []) (by rw [List.append_nil];exact reads)
  have init := h.init.init.post
  rw [h.init.init.mem] at init
  have before := h.repeated.loop.post x hx
  refine ⟨x,hx,b,j,?_,ticks,?_,?_,e,raw.symm,value,?_,?_⟩
  · rw [LinftySVP.Algorithm.run_add,h.init.path,PMF.pure_bind]; exact mem
  · intro k hk v hv
    have := input.src.high
    have base := h.base
    rw [obs k hk v hv]
    dsimp only
    rw [entry.2.frame.old (F+k) (by omega) (by omega),init.copy k hk]
  · intro k hk
    have old := wordsAt_get (Problem.bank_iff.mp input.bank) k hk
    have new := wordsAt_get (Problem.bank_iff.mp e.loaded.ports.durable) k hk
    exact new.trans old.symm
  · have prior := before.2.trans (Nat.add_le_add_right h.init.time _)
    exact (e.time.trans (Nat.add_le_add_right prior _)).trans_eq (by simp only [Nat.add_assoc])
  · intro k le v hv
    exact init.kept.trans (e.prefixes entry.2 k le v hv).2.2.1 (by rw [h.base]; omega)

namespace Published
variable {D : Problem m l} {old : Memory} {start last pc : ℕ} {zs : List (Coeff l)}
    (h : Published D old F start last pc zs z)
include h

/-- Direct row fetches for the next suffix consumer, including a bound
that puts the complete returned array below the new first free word. -/
theorem table :
    (z.mem 41).toNat = zs.length ∧
    (z.mem 218).toNat + zs.length*l ≤ cursor z ∧
    WordsAt z.mem (z.mem 218).toNat (cw zs) ∧
    ∀ j : Fin zs.length, ∀ k : Fin l,
      z.mem ((z.mem 218).toNat+j.val*l+k.val) = row zs j k := by
  obtain ⟨G,_,_,out⟩ := h.actual
  refine ⟨by rw [h.count,Int.toNat_natCast],?_,(PeelRAM.words_iff ..).mpr h.cells,h.cells⟩
  have len : zs.length ≤ (AppendRoots.readback l z.mem).length := by
    rw [h.order]; exact TabSelect.answer_le ..
  have free := Int.ofNat_inj.mp (h.free.symm.trans out.free)
  rw [out.ptr,Int.toNat_natCast,free,← TabAllocate.top_eq,TabAllocate.top]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _

/-- Equality of scores at the cutoff is included. Each retained row is
traced to its final occurrence in the original, unpermuted list. -/
theorem selection :
    let xs := AppendRoots.readback l z.mem
    zs.Nodup ∧ zs.Sublist xs ∧
    (∀ x, x ∈ zs ↔ x ∈ xs ∧ ∀ y ∈ xs,
      score D.A D.t x ≤ score D.A D.t y + (D.c.n₀ : ℚ)^3 * D.qSq) ∧
    ∃ G, start ≤ G ∧ G ≤ last ∧
      (∀ a b : Fin zs.length, a < b →
        TabAllocate.origin G xs.length z.mem a.val < TabAllocate.origin G xs.length z.mem b.val) ∧
      ∀ j : Fin zs.length, ∃ k : Fin xs.length,
        TabAllocate.origin G xs.length z.mem j.val = (k.val : ℤ) ∧
        xs.get k = row zs j ∧ ∀ r, xs.get r = xs.get k → r ≤ k := by
  obtain ⟨G,lo,hi,out⟩ := h.actual
  obtain ⟨nd,sub,mem,ordered,source⟩ := out.value.order
  rw [← h.read]
  refine ⟨nd,sub,mem,G,lo,hi,ordered,?_⟩
  intro j
  obtain ⟨k,eq,x,last,_⟩ := source j
  exact ⟨k,eq,x,last⟩

end Published

#print axioms Launch.round_trip
#print axioms Published.table
#print axioms Published.selection
end CVPRelease.AuxFinish
