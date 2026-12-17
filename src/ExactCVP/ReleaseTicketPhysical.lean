import ExactCVP.ReleaseTicketLoop

/-! Access lemmas for arbitrary placement. These refer to the fetched opcode and
the physical memory immediately before that instruction. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

/-- A physical indirect read during the first `k` instructions. -/
def Loaded (P : Program) (s : State) (k a : ℕ) (v : ℤ) : Prop :=
  ∃ j < k, ∃ u ∈ (run P j s).support, u.halted = false ∧
    ∃ dst src, P[u.pc]? = some (.load dst src) ∧ (u.mem src).toNat = a ∧ u.mem a = v

private theorem observe_iff (m : Memory) (op : Instr) (a : ℕ) (v : ℤ) :
    (a, v) ∈ observe m op ↔
      ∃ dst src, op = .load dst src ∧ (m src).toNat = a ∧ m a = v := by
  cases op <;> simp [observe]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem Executed.loaded_iff {P : Program} {E : Finset ℕ} {s : State} {k : ℕ} {xs : Reads}
    (path : Executed P E s k xs) (a : ℕ) (v : ℤ) :
    Loaded P s k a v ↔ (a, v) ∈ xs := by
  induction path with
  | done => simp [Loaded]
  | @tick s u op k xs live fetch step _ _ ih =>
    rw [List.mem_append, observe_iff, ← ih]
    constructor
    · rintro ⟨j, hj, z, hz, ok, d, r, code, addr, val⟩
      cases j with
      | zero =>
        have eq : z = s := (PMF.mem_support_pure_iff _ _).mp hz
        subst z
        exact .inl ⟨d, r, Option.some.inj (fetch.symm.trans code), addr, val⟩
      | succ j =>
        rw [Nat.add_comm j 1, run_add, step, PMF.pure_bind] at hz
        exact .inr ⟨j, by omega, z, hz, ok, d, r, code, addr, val⟩
    · rintro (⟨d, r, rfl, addr, val⟩ | ⟨j, hj, z, hz, ok, d, r, code, addr, val⟩)
      · exact ⟨0, by omega, s, (PMF.mem_support_pure_iff _ _).mpr rfl, live, d, r, fetch,
          addr, val⟩
      · refine ⟨1+j, by omega, z, ?_, ok, d, r, code, addr, val⟩
        rwa [run_add, step, PMF.pure_bind]

variable {N base t : ℕ} {w : Window} {P : Program} {s : State} {p : Fin N → ℕ}

theorem loadLog_mem (base : ℕ) (p : Fin N → ℕ) (js : List (Fin N)) (a : ℕ) (v : ℤ) :
    (a, v) ∈ loadLog base p js ↔ ∃ i ∈ js, base+i.val = a ∧ (p i : ℤ) = v := by
  simp [loadLog]

/-- A step of a placed search cannot target a record, even transiently. -/
theorem no_array_write {k : ℕ} (b : Bounds w base p t) (safe : WritePrefix P s k writes)
    {j : ℕ} (hj : j < k) {u : State} (hu : u ∈ (run P j s).support)
    (live : u.halted = false) {op : Instr} (fetch : P[u.pc]? = some op) (i : Fin N) :
    writeTarget u.mem op ≠ some (base+i.val) :=
  fun h => b.cell_out i (safe j hj u hu live op fetch _ h)

end CVPRelease.Ticket
