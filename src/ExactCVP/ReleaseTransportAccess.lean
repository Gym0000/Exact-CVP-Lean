import ExactCVP.ReleaseTransportPlaced

/-!
# Locality of the actual indirect instructions

The setup and postlude never address a buffer. Every executed load sees an
original signed input and every executed store writes a final coordinate.
In particular there is no access at the newly computed pointer.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Memory State Program Instr bits run)
open LinftySVP.Layered (memoryAddresses)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access indirect Follows)
open Spec (Coeff)

variable {n L w base src dst j : ℕ} {U : Tiny.Change n} {z : Coeff n}
  {m : Memory} {H : Program} {s t v : State}

/-- The value of a load is specified relative to *entry* memory. -/
def Allowed (m : Memory) (w base src dst : ℕ) (y : Coeff n) : Option Access → Prop
  | none => True
  | some (.read a x) => (a ∈ rg base (n*n) ∨ a ∈ rg src n) ∧ m a = x ∧ bits x ≤ w
  | some (.write a x) => ∃ i : Fin n, a = dst+i.val ∧ x = y i

theorem schedule_allowed (h : Entry L w base src dst U z m) :
    ∀ e ∈ schedule base src dst U z, Allowed m w base src dst (Tiny.push U z) e := by
  let ok := Allowed m w base src dst (Tiny.push U z)
  have quiet : ok none := trivial
  have idle (k : ℕ) : ∀ e ∈ List.replicate k none, ok e := by
    intro e he
    exact (List.eq_of_mem_replicate he).symm ▸ quiet
  rw [schedule, List.forall_mem_append, List.forall_mem_append,
    MatVec.schedule, List.forall_mem_append]
  refine ⟨idle 6, ⟨idle 5, Edge.loopLog_all quiet ?_ _ _⟩, idle 17⟩
  intro i
  have put : ok (some (.write (dst+i.val) (MatVec.product 1 U z i))) :=
    ⟨i, rfl, by simp [MatVec.product, Tiny.push_eq]⟩
  rw [MatVec.rowLog, List.forall_mem_append, List.forall_mem_append,
    MatVec.dotLog, List.forall_mem_append]
  refine ⟨idle 3, ⟨idle 3, Edge.loopLog_all quiet ?_ _ _⟩, ?_⟩
  · intro k
    have mat : ok (some (.read (base+i.val*n+k.val) (U i k))) :=
      ⟨.inl (Edge.row_mem base i k), h.payload.data i k, h.payload.matrixBits i k⟩
    have vec : ok (some (.read (src+k.val) (z k))) :=
      ⟨.inr (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩), h.payload.vec k,
        h.payload.vectorBits k⟩
    simp [MatVec.reads, quiet, mat, vec]
  · simp [quiet, put]

namespace Return

variable (r : Return H s t L w base src dst U z)
include r

theorem follows : Follows H s (schedule base src dst U z) := by
  obtain ⟨_, _, _, obs⟩ := trace r.entry
  exact obs H s rfl r.running r.here

theorem indirect_at (hj : j < ticks n) (hv : v ∈ (run H j s).support) :
    Allowed s.mem w base src dst (Tiny.push U z) (indirect v.mem H[v.pc]?) := by
  have len : j < (schedule base src dst U z).length := by rw [schedule_length]; exact hj
  rw [r.follows j len v hv]
  exact schedule_allowed r.entry _ (List.getElem_mem len)

/-- In particular no previous contents of a destination cell are fetched. -/
theorem load_at (hj : j < ticks n) (hv : v ∈ (run H j s).support) {a b : ℕ}
    (fetch : H[v.pc]? = some (.load a b)) :
    let p := (v.mem b).toNat
    (p ∈ rg base (n*n) ∨ p ∈ rg src n) ∧ p < dst ∧
      s.mem p = v.mem p ∧ bits (v.mem p) ≤ w := by
  have h := r.indirect_at hj hv
  rw [fetch, indirect, Allowed] at h
  refine ⟨h.1, ?_, h.2⟩
  have em := r.entry.matrixEnd
  have ev := r.entry.vectorEnd
  rcases h.1 with h' | h' <;> rw [mem_rg] at h' <;> omega

theorem store_at (hj : j < ticks n) (hv : v ∈ (run H j s).support) {a b : ℕ}
    (fetch : H[v.pc]? = some (.store a b)) :
    ∃ i : Fin n, (v.mem a).toNat = dst+i.val ∧ v.mem b = Tiny.push U z i := by
  have h := r.indirect_at hj hv
  rw [fetch] at h
  exact h

/-- Even a direct operand, control transfer or effective address is strictly
below the vector end, hence also below the future scratch buffer. -/
theorem no_gap_access (hj : j < ticks n) (hv : v ∈ (run H j s).support)
    {op : Instr} (fetch : H[v.pc]? = some op) {a : ℕ} (ha : a ∈ memoryAddresses v.mem op) :
    a < dst+n ∧ a < pointer L dst n := by
  have live := (r.counters_at hj.le hv).1
  have ok := r.operands j hj v hv live op fetch
  suffices before : a < dst+n from ⟨before, before.trans_le (pointer_room L dst n).1⟩
  cases op <;> simp [LinftySVP.WordRAM.Compiler.InstructionBounds, memoryAddresses] at ok ha <;>
    omega

end Return

#print axioms schedule_allowed
#print axioms Return.follows
#print axioms Return.load_at
#print axioms Return.store_at
#print axioms Return.no_gap_access

end CVPRelease.Transport
