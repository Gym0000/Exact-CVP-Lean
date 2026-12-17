import ExactCVP.ReleaseTrialTableImage

/-! # Reading individual descriptors and both positive fractions -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule cold hot)
open Spec (Basis)
open GridSwitch (listAt upperBase next)
open TurnTable (Request direct fallback trial hotAt requests pair readAt encode)
open Positions (firstList secondList)

variable {m n X Y a b N i j k p f d : ℕ} {B : Basis m n} {c : Schedule} {v : Memory}

def slot (v : Memory) (k : ℕ) := readAt v ((v 150).toNat+3*k)

/-- Positivity holds for the signed words themselves, before conversion
to naturals. The ratio is the value at this occurrence in the filter. -/
structure Reference (v : Memory) (xs : List ℚ) (i p : ℕ) : Prop where
  index : i < xs.length
  high : 258 ≤ p
  below : p+1 < (v 150).toNat
  numerator : 0 < v p
  denominator : 0 < v (p+1)
  decode : GridSolve.decode (pair v p) = xs[i]
  value : GridArgs.ratioAt v p = xs[i]
  positive : 0 < xs[i]

theorem reference {xs : List ℚ} (vals : xs = (listAt B d).map GridSolve.decode)
    (data : WordsAt v p (GridRAM.pack (listAt B d))) (lo : 258 ≤ p)
    (hi : p+2*(listAt B d).length ≤ (v 150).toNat) (idx : i < (listAt B d).length) :
    Reference v xs i (p+2*i) := by
  subst xs
  have pos := GridFilter.grid_positive B _ (List.mem_filter.mp
    (show (listAt B d)[i] ∈ (GridRAM.output B).filter (GridFilter.keep B d) from
      List.getElem_mem idx)).1
  obtain ⟨num,den⟩ := (GridRAM.pack_iff _).mp data i idx
  refine ⟨by rw [List.length_map]; exact idx,by omega,by omega,?_,?_,?_,?_,?_⟩
  · rw [num]; exact_mod_cast pos.1
  · rw [den]; exact_mod_cast pos.2
  · rw [List.getElem_map, pair, num, den, Int.toNat_natCast, Int.toNat_natCast]
  · rw [List.getElem_map, GridArgs.ratioAt_eq, num, den, GridSolve.decode_eq,
      Int.cast_natCast, Int.cast_natCast]
  · rw [List.getElem_map]; exact GridFilter.positive_decode pos

theorem Image.cold_reference (h : Image B c X v) (idx : i < (coldPairs B c).length) :
    Reference v (firstList v) i (X+2*i) := by
  refine reference (B := B) (d := cold c n) h.arrays.values.1 h.arrays.coldWords
    h.arrays.high ?_ idx
  rw [h.out.base,Int.toNat_natCast]
  exact (layout B c X).1.le.trans (GridFilter.dest_le ..).1

theorem Image.hot_reference (h : Image B c X v) (idx : j < (hotPairs B c).length) :
    Reference v (secondList v) j (upperBase B c X+2*j) := by
  refine reference (B := B) (d := hot c n) h.arrays.values.2.1 h.arrays.hotWords
    (h.arrays.high.trans (GridFilter.dest_le ..).1) ?_ idx
  rw [h.out.base,Int.toNat_natCast]
  exact (layout B c X).2.le

/-- Identify all three signed words of a physical record, including the
zero fields reserved in the direct and fallback cases. -/
theorem signed_at {rs : List Request} (data : WordsAt v f (encode rs)) (hk : k < rs.length) :
    v (f+3*k) = (rs[k].kind:ℤ) ∧ v (f+3*k+1) = (rs[k].x:ℤ) ∧
      v (f+3*k+2) = (rs[k].y:ℤ) := by
  induction rs generalizing k f with
  | nil => simp at hk
  | cons r rs ih =>
    change WordsAt v f ((r.kind:ℤ) :: (r.x:ℤ) :: (r.y:ℤ) :: encode rs) at data
    rw [wordsAt_cons,wordsAt_cons,wordsAt_cons] at data
    obtain ⟨tag,left,right,rest⟩ := data
    cases k with
    | zero => exact ⟨tag,left,right⟩
    | succ k =>
      rw [show f+3*(k+1) = f+1+1+1+3*k by omega, List.getElem_cons_succ]
      exact ih rest (Nat.lt_of_succ_lt_succ hk)

theorem Image.signed (h : Image B c X v) (hk : k < (v 151).toNat) :
    let p := (v 150).toNat+3*k
    let r := slot v k
    258 ≤ p ∧ p+2 < (v 212).toNat ∧
    v p = (r.kind:ℤ) ∧ v (p+1) = (r.x:ℤ) ∧ v (p+2) = (r.y:ℤ) := by
  obtain ⟨data,_,len,top⟩ := h.stored
  rw [len] at hk
  have lo : 258 ≤ (v 150).toNat := by rw [h.out.base, Int.toNat_natCast]; exact h.arrays.frontier
  rw [TurnTable.encode_length] at top
  dsimp only [slot]
  rw [TurnTable.read_at data hk]
  exact ⟨by omega,by omega,signed_at data hk⟩

theorem classify {r : Request} (atK : (requests X a Y b N)[k]? = some r) :
    (k < a ∧ r = direct X k) ∨ (k = a ∧ r = fallback) ∨
    ∃ l, l < a*b*N ∧ k = a+1+l ∧ r = hotAt X Y b N l := by
  rw [TurnTable.requests_eq] at atK
  obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp atK
  by_cases before : k < a+1
  · rw [List.getElem_append_left (by simp; omega)] at eq
    by_cases directCase : k < a
    · rw [List.getElem_append_left (by simpa), List.getElem_map, List.getElem_range] at eq
      exact .inl ⟨directCase,eq.symm⟩
    · have same : k = a := by omega
      rw [List.getElem_append_right (by simp;omega)] at eq
      simp only [List.length_map, List.length_range, show k-a = 0 by omega] at eq
      exact .inr (.inl ⟨same,eq.symm⟩)
  · rw [List.getElem_append_right (by simp;omega), List.getElem_map, List.getElem_range,
      List.length_append, List.length_map, List.length_range, List.length_singleton] at eq
    simp only [List.length_append,List.length_map,List.length_range,List.length_singleton] at le
    exact .inr (.inr ⟨_,by omega,by omega,eq.symm⟩)

/-- The last digit is the repetition index. All bounds refer to the
observed counts, even if distinct indices yield equal fractions. -/
def Valid (v : Memory) (k : ℕ) (r : Request) : Prop :=
  (k < (v 132).toNat ∧ r = direct (v 131).toNat k ∧ Reference v (firstList v) k r.x) ∨
  (k = (v 132).toNat ∧ r = fallback) ∨
  ∃ i j q, i < (v 132).toNat ∧ j < (v 115).toNat ∧ q < (v 125).toNat ∧
    k = (v 132).toNat+1+((i*(v 115).toNat+j)*(v 125).toNat+q) ∧
    r = trial (v 131).toNat (v 119).toNat i j ∧
    Reference v (firstList v) i r.x ∧ Reference v (secondList v) j r.y

theorem Image.valid (h : Image B c X v) (hk : k < (v 151).toNat) :
    Valid v k (slot v k) := by
  have eq : (TurnTable.read v)[k]? = some (slot v k) := by
    rw [TurnTable.read,List.getElem?_eq_getElem (by rw [List.length_map,List.length_range]; exact hk),
      List.getElem_map,List.getElem_range]
    rfl
  rw [h.out.read_eq] at eq
  have args := h.out.args
  rw [Valid,args.cold,args.hot,args.copies,args.coldBase,args.hotBase]
  simp only [Int.toNat_natCast]
  rcases classify eq with ⟨hi,directEq⟩ | middle | ⟨l,hl,idx,hotEq⟩
  · exact .inl ⟨hi,directEq,by rw [directEq]; exact h.cold_reference hi⟩
  · exact .inr (.inl middle)
  · obtain ⟨rep,_,_,hi,hj⟩ := TurnTable.digits hl
    refine .inr (.inr ⟨_,_,_,hi,hj,Nat.mod_lt l rep,?_,hotEq,?_,?_⟩)
    · rw [Nat.div_add_mod', Nat.div_add_mod', idx]
    · rw [hotEq]; exact h.cold_reference hi
    · rw [hotEq]; exact h.hot_reference hj

#print axioms slot
#print axioms reference
#print axioms Image.cold_reference
#print axioms Image.hot_reference
#print axioms signed_at
#print axioms Image.signed
#print axioms classify
#print axioms Image.valid
end CVPRelease.TrialTable
