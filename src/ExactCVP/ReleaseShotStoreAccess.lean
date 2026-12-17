import ExactCVP.ReleaseShotStorePhysical

/-!
# Instruction witnesses and exclusion of reads on rejection

The log is indexed from zero. Each coordinate starts with the loop test,
then tests register 2. Only an accepted coordinate has a load at offset 2.
The common store is at offset 4 on both paths.
-/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory State Program Instr run)
open LinftySVP.Layered (memoryAddresses AtSteps operands)
open SVPBoost (Reply)
open Chunks (Access indirect)
open Edge (loopLog_all)

variable {P : Program} {s t v : State} {m : Memory} {F d dest n l w k a : ℕ} {r : Reply n}

def loadTick (i : ℕ) : ℕ := 5 + (i*9 + 1 + 1)
def storeTick (i : ℕ) : ℕ := 5 + (i*9 + 1 + 3)

theorem tick_lt (i : Fin n) : loadTick i.val < storeTick i.val ∧ storeTick i.val < ticks n := by
  rw [ticks_eq]
  unfold loadTick storeTick
  omega

theorem log_tick (d dest : ℕ) (r : Reply n) (i : Fin n) {j : ℕ} (hj : j < 6) :
    (accessLog d dest r)[5+(i.val*9+1+j)]? = (cellLog d dest r i)[j]? := by
  let f := fun k : Fin n => cellLog d dest r k.rev
  have len (k : Fin n) : (f k).length = 6 := rfl
  rw [accessLog, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have tick := ScoreRAM.loop_tick len hj n le_rfl i
  rw [tick]
  have idx : (i.rev.castLE (le_refl n)).rev = i := Fin.rev_rev i
  unfold f
  rw [idx]

/-- The only possible indirect instructions and their actual operands. -/
def Allowed (d dest : ℕ) (r : Reply n) : Option Access → Prop
  | none => True
  | some (.read a b) => ∃ z, r = some z ∧ ∃ i : Fin n, a = d+i.val ∧ b = z i
  | some (.write a b) => ∃ i : Fin n, a = dest+i.val ∧ b = r.getD 0 i

theorem log_allowed (d dest : ℕ) (r : Reply n) :
    ∀ a ∈ accessLog d dest r, Allowed d dest r a := by
  have no : Allowed d dest r none := trivial
  rw [accessLog, List.forall_mem_append]
  refine ⟨by simp [no], loopLog_all no ?_ _ _⟩
  intro k
  have put : Allowed d dest r (some (.write (dest+k.rev.val) (r.getD 0 k.rev))) :=
    ⟨k.rev, rfl, rfl⟩
  have get : Allowed d dest r (r.map (fun z => .read (d+k.rev.val) (z k.rev))) := by
    cases r with
    | none => trivial
    | some z => exact ⟨z, rfl, k.rev, rfl, rfl⟩
  simp [cellLog, readLog, no]
  exact ⟨get, put⟩

/-- The compiler introduces only low direct operands. The effective
addresses of its indirect instructions will be checked dynamically. -/
def localOp (op : Instr) : Bool :=
  match op with
  | .load u p => decide (u = 23 ∧ p = 22)
  | .store p u => decide (p = 126 ∧ u = 23)
  | .const u _ | .randBit u | .jmpPos u _ => decide (u < 257)
  | .add u b c | .sub u b c | .mul u b c | .ediv u b c | .emod u b c =>
    decide (u < 257 ∧ b < 257 ∧ c < 257)
  | .halt => true

theorem code_local (pc : ℕ) : (code pc).all localOp = true := rfl

theorem high_access {op : Instr} (ok : localOp op = true)
    (hit : a ∈ memoryAddresses m op) (high : 257 ≤ a) :
    (op = .load 23 22 ∧ a = (m 22).toNat) ∨ (op = .store 126 23 ∧ a = (m 126).toNat) := by
  cases op with
  | load u p | store u p =>
    simp only [localOp, decide_eq_true_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [memoryAddresses] at hit
    simp
    omega
  | halt => cases hit
  | _ => simp [localOp, memoryAddresses] at ok hit; omega

def NoLoad (P : Program) (s : State) (k : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, ∀ u p, P[v.pc]? ≠ some (.load u p)

namespace Returned

variable (h : Returned P F d dest l w r s t)
include h

theorem follows : Chunks.Follows P s (accessLog d dest r) :=
  h.path.accesses P s rfl h.move.start h.placed

theorem allowed (early : k < ticks n) (hv : v ∈ (run P k s).support) :
    Allowed d dest r (indirect v.mem P[v.pc]?) := by
  have lt : k < (accessLog d dest r).length := by rw [accessLog_length]; exact early
  rw [h.follows _ lt v hv]
  exact log_allowed _ _ _ _ (List.getElem_mem lt)

theorem local_fetch (early : k < ticks n) (hv : v ∈ (run P k s).support)
    {op : Instr} (hit : P[v.pc]? = some op) : localOp op = true :=
  List.all_eq_true.mp (code_local s.pc) op
    (Decode.fetched h.path.steps h.move.start h.placed early hv hit)

theorem accesses : AtSteps P (ticks n) s (fun m op => ∀ a ∈ memoryAddresses m op, 257 ≤ a →
    (op = .load 23 22 ∧ a = (m 22).toNat ∧ ∃ z, r = some z ∧
      ∃ i : Fin n, a = d+i.val ∧ m a = z i ∧ s.mem a = z i) ∨
    (op = .store 126 23 ∧ a = (m 126).toNat ∧ operands m op = [m 126, m 23] ∧
      ∃ i : Fin n, a = dest+i.val ∧ m 23 = r.getD 0 i)) := by
  intro j early u hu _ op hit a ha hi
  have ok := h.allowed early hu
  rw [hit] at ok
  rcases high_access (h.local_fetch early hu hit) ha hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨z, hz, i, idx, val⟩ := ok
    exact Or.inl ⟨rfl, rfl, z, hz, i, idx, val, by rw [idx]; exact h.entry.cells z hz i⟩
  · exact Or.inr ⟨rfl, rfl, rfl, ok⟩

theorem no_load (reject : r = none) : NoLoad P s (ticks n) := by
  intro j early u hu a b hit
  have ok := h.allowed early hu
  rw [hit, reject] at ok
  obtain ⟨_, contra, _⟩ := ok
  contradiction

/-- Even direct accesses to the source buffer are excluded. -/
theorem rejected_accesses (reject : r = none) :
    AtSteps P (ticks n) s (fun m op => ∀ a ∈ memoryAddresses m op,
      a < 257 ∨ (op = .store 126 23 ∧ dest ≤ a ∧ a < dest+n ∧ a < d ∧ m 23 = 0)) := by
  intro j early u hu live op hit a ha
  by_cases lo : a < 257
  · exact .inl lo
  rcases h.accesses j early u hu live op hit a ha (by omega) with
    ⟨_, _, z, hz, _⟩ | ⟨eq, _, _, i, rfl, val⟩
  · rw [reject] at hz
    contradiction
  · have := h.layout.sep
    exact .inr ⟨eq, by omega, by omega, by omega, by rw [val, reject]; rfl⟩

theorem store_at (i : Fin n) (hv : v ∈ (run P (storeTick i.val) s).support) :
    v.halted = false ∧ P[v.pc]? = some (.store 126 23) ∧
      v.mem 126 = ((dest+i.val : ℕ) : ℤ) ∧ v.mem 23 = r.getD 0 i := by
  have early := (tick_lt i).2
  have lt : storeTick i.val < (accessLog d dest r).length := by rw [accessLog_length]; exact early
  have slot : (accessLog d dest r)[storeTick i.val]? =
      some (some (.write (dest+i.val) (r.getD 0 i))) :=
    log_tick d dest r i (j := 3) (by decide)
  rw [List.getElem?_eq_getElem lt, ← h.follows _ lt v hv] at slot
  have lve := (h.prefix_state early.le hv).1
  have high := h.layout.high
  cases hit : P[v.pc]? with
  | none => simp [hit, indirect] at slot
  | some op =>
    have kind := h.local_fetch early hv hit
    cases op <;> simp [hit, indirect] at slot
    simp only [localOp, decide_eq_true_eq] at kind
    obtain ⟨rfl, rfl⟩ := kind
    exact ⟨lve, rfl, by omega, slot.2⟩

theorem load_at {z : Spec.Coeff n} (accept : r = some z) (i : Fin n)
    (hv : v ∈ (run P (loadTick i.val) s).support) :
    v.halted = false ∧ P[v.pc]? = some (.load 23 22) ∧
      v.mem 22 = ((d+i.val : ℕ) : ℤ) ∧ v.mem (d+i.val) = z i ∧ s.mem (d+i.val) = z i := by
  have early := (tick_lt i).1.trans (tick_lt i).2
  have lt : loadTick i.val < (accessLog d dest r).length := by rw [accessLog_length]; exact early
  have slot : (accessLog d dest r)[loadTick i.val]? = some (some (.read (d+i.val) (z i))) := by
    rw [loadTick, log_tick d dest r i (j := 1) (by decide), accept]
    rfl
  rw [List.getElem?_eq_getElem lt, ← h.follows _ lt v hv] at slot
  have lve := (h.prefix_state early.le hv).1
  have high := h.layout.high
  have sep := h.layout.sep
  cases hit : P[v.pc]? with
  | none => simp [hit, indirect] at slot
  | some op =>
    have kind := h.local_fetch early hv hit
    cases op <;> simp [hit, indirect] at slot
    simp only [localOp, decide_eq_true_eq] at kind
    obtain ⟨rfl, rfl⟩ := kind
    exact ⟨lve, rfl, by omega, by rw [← slot.1]; exact slot.2, h.entry.cells z accept i⟩

/-- The physical store exists even if the old contents already equal
the prescribed output word. -/
theorem store_event (i : Fin n) :
    ∃ v ∈ (run P (storeTick i.val) s).support, v.halted = false ∧
      P[v.pc]? = some (.store 126 23) ∧ v.mem 126 = ((dest+i.val : ℕ) : ℤ) ∧
      v.mem 23 = r.getD 0 i := by
  obtain ⟨v, hv⟩ := (run P (storeTick i.val) s).support_nonempty
  exact ⟨v, hv, h.store_at i hv⟩

/-- At positive rank, acceptance forces a real load even of a zero.
The converse is independent of the source contents. -/
theorem no_load_iff (pos : 0 < n) : NoLoad P s (ticks n) ↔ r = none := by
  refine ⟨?_, h.no_load⟩
  intro no
  cases hr : r with
  | none => rfl
  | some z =>
    let i : Fin n := ⟨0, pos⟩
    obtain ⟨v, hv⟩ := (run P (loadTick i.val) s).support_nonempty
    exact (no _ ((tick_lt i).1.trans (tick_lt i).2) v hv _ _ (h.load_at hr i hv).2.1).elim

end Returned

end CVPRelease.ShotStore
