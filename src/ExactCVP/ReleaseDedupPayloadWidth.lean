import ExactCVP.ReleaseDedupPayloadProjections
import ExactCVP.ReleaseSetupCounters

/-! # Least packed magnitude width of a signed table -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
variable {d : ℕ} {x : Fin d → ℤ}

/-- Flatten in the same order as physical address increments. -/
def flat (X : IntTable r m) (i : Fin (r*m)) := X i.divNat i.modNat

/-- Largest magnitude in the first k words, with zero for the empty prefix. -/
def peak (x : Fin d → ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if h : j < d then max (peak x j) (x ⟨j,h⟩).natAbs else peak x j

/-- Largest magnitude over the rows, including the empty maximum zero. -/
def tablePeak (X : IntTable r m) := peak (fun i => (peak (X i) m : ℤ)) r

/-- The logical value of the descriptor installed by the scan. -/
def dataWidth (X : IntTable r m) :=
  let a := tablePeak X
  if a = 0 then 0 else a.log2+1

theorem peak_step (x : Fin d → ℤ) (j : Fin d) :
    peak x (j.val+1) = max (peak x j.val) (x j).natAbs := by
  rw [peak, dite_eq_left j.isLt]

theorem peak_le_iff (x : Fin d → ℤ) (k b : ℕ) :
    peak x k ≤ b ↔ ∀ i : Fin d, i.val < k → (x i).natAbs ≤ b := by
  induction k with
  | zero => simp [peak]
  | succ k ih =>
    rw [peak]
    split
    · rename_i hk
      rw [max_le_iff, ih]
      constructor
      · rintro ⟨prev, cur⟩ i hi
        by_cases eq : i.val = k
        · rw [show i = ⟨k, hk⟩ from Fin.ext eq]
          exact cur
        · exact prev i (by omega)
      · intro all
        exact ⟨fun i hi => all i (by omega), all ⟨k, hk⟩ (by simp)⟩
    · rw [ih]
      exact forall_congr' (fun i => by have := i.isLt; simp [show i.val < k by omega,
        show i.val < k+1 by omega])

theorem peak_mono (x : Fin d → ℤ) {i j : ℕ} (h : i ≤ j) : peak x i ≤ peak x j :=
  (peak_le_iff ..).mpr fun a ha => (peak_le_iff ..).mp le_rfl a (ha.trans_le h)

theorem peak_fits (x : Fin d → ℤ) (k : ℕ) :
    (peak x k).size ≤ w ↔ ∀ i : Fin d, i.val < k → bitCount (x i) ≤ w := by
  simp only [LinftySVP.Algorithm.bits, FasterSVP.RAM.bits, Nat.size_le]
  have pos : 0 < 2^w := by positivity
  rw [show peak x k < 2^w ↔ peak x k ≤ 2^w-1 by omega, peak_le_iff]
  exact forall_congr' fun i => forall_congr' fun _ => by omega

theorem tablePeak_eq (X : IntTable r m) : tablePeak X = peak (flat X) (r*m) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [tablePeak, peak_le_iff, peak_le_iff]
  simp only [Int.natAbs_natCast, peak_le_iff]
  constructor
  · exact fun h i _ => h _ i.divNat.isLt _ i.modNat.isLt
  · intro h i _ j _
    let k := finProdFinEquiv (i,j)
    have eq : (k.divNat, k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply (i,j)
    have val := h k k.isLt
    unfold flat at val
    rwa [show k.divNat = i from congrArg Prod.fst eq,
      show k.modNat = j from congrArg Prod.snd eq] at val

theorem dataWidth_eq (X : IntTable r m) : dataWidth X = (peak (flat X) (r*m)).size := by
  rw [← tablePeak_eq]
  unfold dataWidth
  dsimp only
  split
  · rename_i zero
    rw [zero, Nat.size_zero]
  · rename_i ne
    exact le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le ne)) (Nat.size_le.mpr Nat.lt_log2_self)

/-- The computed value is the least admissible magnitude width, including
empty tables, all-zero tables and negative powers of two. -/
theorem dataWidth_le_iff : dataWidth X ≤ w ↔ FitsTable w X := by
  rw [dataWidth_eq, ← tablePeak_eq, tablePeak, peak_fits]
  simp only [Setup.bits_nat, peak_fits]
  exact ⟨fun h i j => h i i.isLt j j.isLt, fun h i _ j _ => h i j⟩

theorem dataWidth_fits (X : IntTable r m) : FitsTable (dataWidth X) X :=
  dataWidth_le_iff.mp le_rfl

theorem dataWidth_empty (X : IntTable 0 m) : dataWidth X = 0 :=
  Nat.eq_zero_of_le_zero (dataWidth_le_iff.mpr (fun i => Fin.elim0 i))

theorem dataWidth_zero_dim (X : IntTable r 0) : dataWidth X = 0 :=
  Nat.eq_zero_of_le_zero (dataWidth_le_iff.mpr (fun _ j => Fin.elim0 j))

#print axioms peak_step
#print axioms peak_le_iff
#print axioms peak_mono
#print axioms peak_fits
#print axioms tablePeak_eq
#print axioms dataWidth_eq
#print axioms dataWidth_empty
#print axioms dataWidth_zero_dim
#print axioms tablePeak
#print axioms peak
#print axioms dataWidth
#print axioms dataWidth_le_iff
#print axioms dataWidth_fits

end CVPRelease.DedupPayload
