import ExactCVP.ReleaseIssued
import ExactCVP.ReleaseBatchPick

/-! The projected matrix ends before the clean suffix. All addresses in that suffix
are functions of the entry words and, for the decoder, the length produced by the wire. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory bits)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

def k (n : ℕ) := n + 3
def score (free m : ℕ) := free + m
def a (free m r n : ℕ) := score free m + r + k n
def fields (free m r n : ℕ) := a free m r n + (r + k n) * r
def p (free m r n : ℕ) := fields free m r n + QueryRAM.count m r
def F (free m r n l : ℕ) := Issued.frontier (p free m r n) l

variable {x free m r n w l : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r} {s : Memory}

/-- Exactly the six live registers of the transpose return. -/
structure Registers (x free m r n : ℕ) (e : ℤ) (s : Memory) : Prop where
  rows : s 230 = (m : ℤ)
  cols : s 231 = (r : ℤ)
  base : s 232 = (x : ℤ)
  denom : s 235 = e
  next : s 239 = (free : ℤ)
  original : s 240 = (n : ℤ)

/-- The resident input. No assumptions about other low registers are needed. -/
structure Entry (x free n : ℕ) (e : ℤ) (X : Mat m r) (Q : Basis m r) (s : Memory) : Prop
    extends Registers x free m r n e s where
  rowsPos : 0 < m
  rankPos : 0 < r
  rankLe : r ≤ n
  full : LinearIndependent ℚ Q.col
  high : 258 ≤ x
  below : x + m*r ≤ free
  matrix : Edge.TableAt s x X
  pos : 0 < e
  rep : QueryRAM.Represents X e Q
  clean : Guest.Clean free s

theorem Entry.cleared (h : Entry x free n e X Q s) : ShortestRAM.Cleared Q X (e : ℚ) :=
  ⟨by exact_mod_cast h.pos, h.rep⟩

theorem Entry.freeHigh (h : Entry x free n e X Q s) : 258 ≤ free :=
  h.high.trans ((Nat.le_add_right ..).trans h.below)

theorem Entry.rank_length (h : Entry x free n e X Q s) : r ≤ (svpBits Q).length :=
  (Nat.le_mul_of_pos_left r h.rowsPos).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 6)).trans (Rect.entry_count_le Q))

theorem square_end (free m r n : ℕ) : a free m r n + r*r ≤ fields free m r n := by
  rw [fields, Nat.add_mul]
  omega

theorem bank_ge (free m r n l : ℕ) : p free m r n ≤ F free m r n l := by
  unfold F Issued.frontier Issued.dst Issued.out
  omega

theorem Entry.layout (h : Entry x free n e X Q s) :
    Issued.Layout x (a free m r n) (fields free m r n) (p free m r n) m r := by
  have b := h.below
  have hi := h.high
  have sq := square_end free m r n
  have lo : free ≤ a free m r n := by unfold a score; omega
  unfold p
  exact ⟨by omega, by omega, by omega, by omega, by omega, le_rfl,
    apart_disjoint (.inl (by omega)), apart_disjoint (.inl sq)⟩

theorem Entry.buffers (h : Entry x free n e X Q s) (w l : ℕ) :
    ShortestRAM.Buffers (BatchPick.arena (F free m r n l) w m r l)
      x free (a free m r n) (score free m) m r (k n) := by
  have hi := h.high
  have b := h.below
  have upper : a free m r n + (r+k n)*r ≤
      (BatchPick.arena (F free m r n l) w m r l).hi :=
    (Nat.le_add_right (fields free m r n) _).trans (bank_ge free m r n l)
  have start : score free m + (r+k n) = a free m r n := (Nat.add_assoc ..).symm
  have q : free + m = score free m := rfl
  exact ⟨⟨hi, by omega, by omega, by omega, by omega, by omega, upper, by omega,
    apart_disjoint (.inl (by omega)), apart_disjoint (.inl q.le),
    apart_disjoint (.inr start.le)⟩, apart_disjoint (.inl (by omega)),
    apart_disjoint (.inl (by omega))⟩

/-- The physical row enumeration uses the transpose convention for the unit vectors. -/
theorem units_one : (SVPBoost.unit (n := r)) = (1 : Mat r r) := by
  funext i j
  simp [SVPBoost.unit, Matrix.one_apply, Fin.ext_iff, eq_comm]

noncomputable def inputWidth (e : ℤ) (X : Mat m r) := QueryRAM.inputBits e X 1

theorem inputWidth_le (small : Edge.FitsTable w X) :
    inputWidth e X ≤ bits e + w + 1 := by
  have bx : QueryRAM.tableBits X ≤ w := by
    simpa only [QueryRAM.tableBits, Finset.sup_le_iff, Finset.mem_univ, forall_true_left] using
      (show ∀ i j, bits (X i j) ≤ w from small)
  have bi : QueryRAM.tableBits (1 : Mat r r) ≤ 1 := by
    simp only [QueryRAM.tableBits, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    exact QueryRAM.identity_fits r le_rfl
  unfold inputWidth QueryRAM.inputBits
  omega

#print axioms Entry.layout
#print axioms Entry.buffers
#print axioms units_one
#print axioms inputWidth_le

end CVPRelease.BatchSetup
