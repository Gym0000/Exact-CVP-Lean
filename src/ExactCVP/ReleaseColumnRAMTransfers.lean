import ExactCVP.ReleaseColumnRAMSchedule

/-!
# Address and width checks for every transferred word

Every indirect read comes from either the protected rational pairs or
the completed row-major table. The value observed by every load and
store agrees with the word in the final memory at that address.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open Edge (Log)
open Chunks (Access)
variable {m n s p q L l d : ℕ} {X : Split.IntTable m n} {t : Fin m → ℤ}
  {u : Memory} {B : Basis m n} {y : Fin m → ℚ} {c : Schedule}
  {P : Program} {x z : State}

def Transfer (L s p l : ℕ) (u : Memory) : Option Access → Prop
  | none => True
  | some (.read a v) => (a ∈ rg s (2*l) ∨ a ∈ rg p l) ∧ u a = v ∧ bits v ≤ L
  | some (.write a v) => a ∈ rg p (2*l) ∧ u a = v ∧ bits v ≤ L

theorem gather_transfers {read : Fin d → ℕ} {f : Fin d → ℤ}
    (a : ℕ) (src : ∀ i, read i ∈ rg p l) (dst : ∀ i : Fin d, q+i.val ∈ rg p (2*l))
    (cell : ∀ i, u (read i) = f i) (out : Edge.RowAt u q f) (fit : Edge.Fits L f) :
    ∀ e ∈ gatherLog a q read f, Transfer L s p l u e := by
  have no : Transfer L s p l u none := trivial
  rw [gatherLog, List.forall_mem_append]
  refine ⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩
  intro i
  rw [visitLog, List.forall_mem_append]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain rfl := (List.mem_replicate.mp he).2
    exact no
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨.inr (src i), cell i, fit i⟩, dst i, out i, fit i⟩

theorem transpose_transfers (h : Cached p (p+(m*n+m)) X t u)
    (matrix : Edge.FitsTable L X) (target : Edge.Fits L t) :
    ∀ e ∈ transposeLog p (p+(m*n+m)) X t, Transfer L s p (m*n+m) u e := by
  have eq := Nat.mul_comm n m
  have no : Transfer L s p (m*n+m) u none := trivial
  rw [transposeLog, List.forall_mem_append, List.forall_mem_append]
  refine ⟨?_, gather_transfers _ ?_ ?_ ?_ (Edge.tableAt_iff_flat.mp h.columns)
    (fun i => matrix i.modNat i.divNat), gather_transfers _ ?_ ?_ h.original.target h.target target⟩
  · intro e he
    obtain rfl := (List.mem_replicate.mp he).2
    exact no
  · intro i
    have bound := source_bound i
    rw [mem_rg]
    omega
  · intro i
    rw [mem_rg]
    omega
  · intro i
    simpa only [sourceOffset, Nat.add_assoc] using h.original.matrix i.modNat i.divNat
  · intro i
    rw [mem_rg]
    omega
  · intro i
    rw [mem_rg]
    omega

theorem Placed.transfer_log (h : Placed c B y P x z) :
    let s := (x.mem 208).toNat
    let p := (x.mem 206).toNat
    ∀ e ∈ phaseLog s p B y, Transfer (cvpBits B y).length s p (m*n+m) z.mem e := by
  intro s p
  let L := (cvpBits B y).length
  let l := m*n+m
  obtain ⟨a, b, cut⟩ := h.cuts
  have out := h.result
  have fields := out.protectedInput.fields.2
  rw [out.protectedInput.bank 208 (by decide) (by decide)] at fields
  have ready := DenomRAM.parsed_ready out.descriptors fields
  have eq : p = SafeStart.free L m n := by
    unfold p
    rw [h.entry.ready.firstFree, Int.toNat_natCast]
  have cache : Cached p (p+l) (rowData B y) (GramScale.rhs B y) z.mem := by
    rw [eq]; exact cut.memory.cache
  have frame : SameOutside (transposeWrites (p+l) l) b.mem z.mem := by
    rw [eq]; exact cut.copy.frame
  have hp : 257 < p := eq.symm ▸ free_high L m n
  obtain ⟨matrix, target⟩ := prepared_fit out.prepared
  have no : Transfer L s p l z.mem none := trivial
  rw [phaseLog, List.forall_mem_append, List.forall_mem_append]
  refine ⟨?_, ?_, transpose_transfers cache matrix target⟩
  · intro e he
    obtain rfl := (List.mem_replicate.mp he).2
    exact no
  · intro e he
    have allow := DenomRAM.schedule_allowed ready e he
    have width := DenomRAM.public_payload B y
    rcases e with _ | ⟨addr, val⟩ | ⟨addr, val⟩
    · exact no
    · exact ⟨.inl allow.1, allow.2.1, allow.2.2.trans width⟩
    · obtain ⟨i, rfl, rfl, size⟩ := allow
      have lt : i.val < l := i.isLt
      have keep := frame (p+i.val) (by rw [mem_transpose]; omega)
      exact ⟨mem_rg.mpr (by unfold l at lt; omega),
        keep.trans (cut.denominator.result.table i), size.trans width⟩

/-- The check is made against the real fetched instruction, on all
supported prefixes. The data bound is the original CVP bit length. -/
theorem Placed.indirect (h : Placed c B y P x z) :
    ∀ k < ticks m n, ∀ a ∈ (run P k x).support,
      Transfer (cvpBits B y).length (x.mem 208).toNat (x.mem 206).toNat (m*n+m) z.mem
        (Chunks.indirect a.mem P[a.pc]?) := by
  intro k hk a ha
  have lt : k < (phaseLog (x.mem 208).toNat (x.mem 206).toNat B y).length := by
    rw [phaseLog_length]; exact hk
  rw [h.follows k lt a ha]
  exact h.transfer_log _ (List.getElem_mem lt)

#print axioms transpose_transfers
#print axioms Placed.transfer_log
#print axioms Placed.indirect
end CVPRelease.ColumnRAM
