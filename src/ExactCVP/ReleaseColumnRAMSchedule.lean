import ExactCVP.ReleaseColumnRAMPlaced
import ExactCVP.ReleaseColumnRAMAccess

/-!
# Physical accesses for the complete phase

The list describes the actual fetch at each tick on every supported state.
Filtering it to store addresses counts physical writes even when the sparse
memory already contained the same value.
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

open Edge (Log Observed)
open SafeStart (free)
variable {m n p q s d : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {v : Memory} {c : Schedule} {P : Program} {x z : State}

def phaseLog (s p : ℕ) (B : Basis m n) (t : Fin m → ℚ) : Log :=
  List.replicate 6 none ++ (DenomRAM.schedule s p (DenomRAM.pairs B t) ++
    transposeLog p (p+(m*n+m)) (rowData B t) (GramScale.rhs B t))

theorem phaseLog_length (s p : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    (phaseLog s p B t).length = ticks m n := by
  rw [phaseLog, List.length_append, List.length_append, DenomRAM.schedule_length,
    transposeLog_length]
  rfl

theorem phase_observed (h : Entry c B t v) :
    Observed phaseText v (phaseLog (v 208).toNat (v 206).toNat B t) := by
  rw [h.pointers.matrix, h.ready.firstFree, Int.toNat_natCast, Int.toNat_natCast]
  let L := (cvpBits B t).length
  obtain ⟨_, _, _, path⟩ := stages h
  have first : Observed (block descriptorOps) v (List.replicate 6 none) :=
    Observed.ops _ (by simp [descriptorOps, Named.Op.lower]) rfl
  have kernel := DenomRAM.denom_accesses (denom_layout L m n)
    (DenomRAM.parsed_ready path.setup.args path.setup.data) (DenomRAM.wire_env B t le_rfl)
  have source := source_of_kernel h path.init.frame path.kernel.frame path.row
  obtain ⟨matrix, target⟩ := prepared_fit path.row
  have copy := transpose_observed (layout B t) source matrix target
  exact first.seq path.init.toExactRun rfl
    (kernel.seq path.kernel.toExactRun (DenomRAM.schedule_length ..) copy)

theorem Placed.follows (h : Placed c B t P x z) :
    Chunks.Follows P x (phaseLog (x.mem 208).toNat (x.mem 206).toNat B t) :=
  phase_observed h.entry P x rfl h.exec.start h.exec.here

def descending (p d : ℕ) := (List.range d).reverse.map (p + ·)

theorem store_order (s p : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    let l := m*n+m
    let q := p+l
    (phaseLog s p B t).filterMap DenomRAM.storeAddress =
      descending p l ++ (descending q (n*m) ++ descending (q+n*m) m) := by
  rw [phaseLog, List.filterMap_append, List.filterMap_append, DenomRAM.stores_exact,
    transpose_stores]
  rfl

theorem descending_count (p d a : ℕ) :
    (descending p d).count a = if p ≤ a ∧ a < p+d then 1 else 0 := by
  have mem : a ∈ descending p d ↔ p ≤ a ∧ a < p+d := by
    simp only [descending, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro h
      exact ⟨a-p, by omega, by omega⟩
  split
  · rename_i inside
    have unique : (descending p d).Nodup :=
      (List.nodup_reverse.mpr List.nodup_range).map (fun _ _ h => Nat.add_left_cancel h)
    exact List.count_eq_one_of_mem unique (mem.mpr inside)
  · rename_i outside
    exact List.count_eq_zero_of_not_mem (fun h => outside (mem.mp h))

/-- Every single slot in the two adjacent blocks receives exactly one
indirect store. There are no other indirect stores. -/
theorem stores_exact (s p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : ℕ) :
    let l := m*n+m
    ((phaseLog s p B t).filterMap DenomRAM.storeAddress).count a =
      if p ≤ a ∧ a < p+l+l then 1 else 0 := by
  dsimp only
  rw [store_order, List.count_append, List.count_append, descending_count, descending_count,
    descending_count, Nat.mul_comm n m]
  split_ifs <;> omega

/-- This statement uses the source and destination registers before the
first instruction and makes no reference to a precomputed address list. -/
theorem Placed.stores (h : Placed c B t P x z) :
    let p := (x.mem 206).toNat
    let l := m*n+m
    ∃ log : Log, log.length = ticks m n ∧ Chunks.Follows P x log ∧
      ∀ a, (log.filterMap DenomRAM.storeAddress).count a =
        if p ≤ a ∧ a < p+l+l then 1 else 0 :=
  ⟨_, phaseLog_length .., h.follows, stores_exact _ _ B t⟩

#print axioms phase_observed
#print axioms Placed.follows
#print axioms store_order
#print axioms stores_exact
#print axioms Placed.stores
end CVPRelease.ColumnRAM
