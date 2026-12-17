import ExactCVP.ReleaseFlagContracts

/-!
# What must survive a greedy iteration

The old high memory need only be protected up to the start of the
write arena. In particular the parts of the preceding query copy that
became dirty are never assumed to have been erased.
-/
namespace CVPRelease.FlagBank
open LinftySVP.Algorithm (Memory State)
open FlagLayout (Bases Header Layout)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open GramCore (Data Column)
open Tiny (Change)

variable {L m n i d : ℕ} {a : Bases} {c : Schedule} {D : ℤ} {X : Data m n}
    {y : Column m} {U : Change n} {A : Basis m n} {t : Fin m → ℚ}
    {s v u : Memory}

def Before (d : ℕ) (s u : Memory) : Prop :=
  ∀ j, 258 ≤ j → j < d → u j = s j

def Reserved (s u : Memory) : Prop := ∀ j, 240 ≤ j → j < 256 → u j = s j

theorem Before.seq {e : ℕ} (h : Before d s v) (other : Before e v u) (le : d ≤ e) :
    Before d s u := fun j lo hi => (other j lo (hi.trans_le le)).trans (h j lo hi)

theorem Reserved.seq (h : Reserved s v) (other : Reserved v u) :
    Reserved s u := fun j lo hi => (other j lo hi).trans (h j lo hi)

theorem header (h : Header c L m n D a i s) (keep : Reserved s u) : Header c L m n D a i u := by
  cases h
  constructor <;> apply Eq.trans (keep _ (by decide) (by decide)) <;> assumption

theorem table {p r : ℕ} {Y : Split.IntTable m r} (data : Edge.TableAt s p Y)
    (low : 258 ≤ p) (high : p+m*r ≤ d) (keep : Before d s u) : Edge.TableAt u p Y := by
  intro j k
  have endAt := Edge.flat_bound j k
  exact (keep _ (by omega) (by omega)).trans (data j k)

theorem packed {p : ℕ} (data : GramRAM.Packed s p X y) (low : 258 ≤ p)
    (high : p+(n*m+m) ≤ d) (keep : Before d s u) : GramRAM.Packed u p X y := by
  intro j hj k
  have endAt := Nat.mul_le_mul_right m hj
  exact (keep _ (by omega) (by omega)).trans (data j hj k)

/-- Live integer inputs; the free tail is a separate resource. -/
structure Current (c : Schedule) (L : ℕ) (D : ℤ) (a : Bases) (i : ℕ)
    (X : Data m n) (y : Column m) (U : Change n) (s : Memory) : Prop where
  lay : Layout L m n a
  bank : Header c L m n D a i s
  vectors : GramRAM.Packed s a.cols X y
  coeff : Edge.TableAt s a.change U

theorem current (h : FlagLayout.Data c A t a X U i s) :
    Current c (cvpBits A t).length (Twice.inputDen A t) a i X (GramScale.rhs A t) U s :=
  ⟨h.layout,h.header,GramRAM.packed_iff.mpr ⟨h.columns,h.rhs⟩,h.coeff⟩

theorem Current.keep (h : Current c L D a i X y U s) (reg : Reserved s u)
    (high : Before a.free s u) : Current c L D a i X y U u := by
  have lim := (Nat.le_add_right a.change (n*n)).trans h.lay.transformation
  exact ⟨h.lay,header h.bank reg,packed h.vectors h.lay.colsHigh (h.lay.matrix.trans lim) high,
    table h.coeff h.lay.changeHigh h.lay.transformation high⟩

theorem put {a' : Bases} {i' : ℕ} {Y : Data m n} {V : Change n}
    (h : FlagLayout.Data c A t a X U i s) (high : Before a.free s u)
    (now : Current c (cvpBits A t).length (Twice.inputDen A t) a' i' Y (GramScale.rhs A t) V u)
    (clean : Guest.Clean a'.free u) : FlagLayout.Data c A t a' Y V i' u := by
  let L := (cvpBits A t).length
  let p := SafeStart.free L m n
  have low : 258 ≤ p := ColumnRAM.free_high L m n
  have last : p+(m*n+m) ≤ a.free :=
    h.layout.consumed.trans ((Nat.le_add_right ..).trans
      (h.layout.matrix.trans ((Nat.le_add_right ..).trans h.layout.transformation)))
  have raw : SafeStart.a L + Input.fieldCount m n = p := by
    rw [show p = _ from ColumnRAM.free_eq L m n,Input.fieldCount]; omega
  refine ⟨now.lay,now.bank,?_,table h.scores low (by change p + m*n ≤ a.free; omega) high,?_,now.vectors.col,
    now.vectors.target,now.coeff,clean⟩
  · intro j
    have hi : j.val < Input.fieldCount m n := j.isLt.trans_eq (Input.fields_length A t)
    apply Eq.trans _ (h.original j)
    apply high
    · exact (show 258 ≤ SafeStart.a L from Nat.le_add_right ..).trans (Nat.le_add_right ..)
    · change SafeStart.a L + j.val < _
      omega
  · intro j
    apply Eq.trans _ (h.target j)
    apply high <;> unfold p L at * <;> omega

#print axioms Current.keep
#print axioms put
end CVPRelease.FlagBank
