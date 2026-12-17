import ExactCVP.ReleaseTrialStockMovement

/-! # Ordered, resident descriptors with an immutable exclusive end -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open TurnTable (requests encode read pair_list)
open Positions (firstList secondList)

def records (B : Basis m n) (c : Schedule) (X : ℕ) :=
  requests X (coldPairs B c).length (upperBase B c X) (hotPairs B c).length (copies c n)

theorem records_length (B : Basis m n) (c : Schedule) (X : ℕ) :
    (records B c X).length = total B c := TurnTable.requests_length ..

/-- F is the first word beyond the original table, even after additional
allocation. No requirement is made here on the new frontier register. -/
structure Tables (B : Basis m n) (c : Schedule) (X F : ℕ) (v : Memory) : Prop where
  high : 265 ≤ X
  arrays : TrialTable.Arrays B c X v
  base : v 150 = (next B c X:ℤ)
  count : v 151 = (total B c:ℤ)
  stop : next B c X + 3*total B c = F
  words : WordsAt v (next B c X) (encode (records B c X))

theorem tables (im : TrialTable.Image B c X u) (fr : Frame (atReg u 212) u v)
    (hi : 265 ≤ X) : Tables B c X (atReg u 212) v := by
  obtain ⟨a,b⟩ := TrialTable.layout B c X
  have stop : next B c X + 3*total B c = atReg u 212 := (atReg_eq im.out.next).symm
  have args := im.arrays.args
  have keep := fr.port
  refine ⟨hi,⟨by omega,?_,?_,?_⟩,(keep 150 (by decide)).trans im.out.base,
    (keep 151 (by decide)).trans im.out.length,stop,?_⟩
  · cases args
    constructor <;> apply Eq.trans (keep _ (by decide)) <;> assumption
  · apply fr.words im.arrays.coldWords hi
    rw [GridRAM.pack_length]
    omega
  · apply fr.words im.arrays.hotWords (by omega)
    rw [GridRAM.pack_length]
    omega
  · apply fr.words im.out.table (by omega)
    rw [TurnTable.encoded_length]
    exact stop.le

namespace Tables
variable (h : Tables B c X F v)
include h

theorem locations :
    atReg v 131 = X ∧ atReg v 119 = upperBase B c X ∧
    atReg v 150 = next B c X ∧ atReg v 151 = total B c :=
  ⟨atReg_eq h.arrays.args.coldBase, atReg_eq h.arrays.args.hotBase,
    atReg_eq h.base, atReg_eq h.count⟩

theorem ends :
    265 ≤ atReg v 131 ∧
    atReg v 131 + 2*atReg v 132 = atReg v 119 ∧
    atReg v 119 + 2*atReg v 115 = atReg v 150 ∧
    atReg v 150 + 3*atReg v 151 = F ∧ atReg v 150 < F := by
  obtain ⟨l,r,d,k⟩ := h.locations
  rw [l,r,d,k,atReg_eq h.arrays.args.cold,atReg_eq h.arrays.args.hot]
  obtain ⟨a,b⟩ := TrialTable.layout B c X
  refine ⟨h.high,a,b,h.stop,?_⟩
  rw [← h.stop,TrialTable.total_eq]
  omega

theorem table : NextTurn.Table v X (coldPairs B c) (upperBase B c X) (hotPairs B c)
    (copies c n) (next B c X) (records B c X) := by
  have hi := h.high
  obtain ⟨a,b⟩ := TrialTable.layout B c X
  exact ⟨h.arrays.args,
    NextTurn.rows_of_pack h.arrays.coldWords (fun _ => by omega)
      (NextTurn.accepted_positive B (cold c n)),
    NextTurn.rows_of_pack h.arrays.hotWords (fun _ => by omega)
      (NextTurn.accepted_positive B (hot c n)),
    by omega,h.base,by rw [records_length]; exact h.count,h.words,
    fun _ hr => NextTurn.origin hr⟩

theorem physical :
    NextTurn.Table v (atReg v 131) (coldPairs B c) (atReg v 119) (hotPairs B c)
      (atReg v 125) (atReg v 150) (read v) ∧
    atReg v 151 = (read v).length ∧ atReg v 150 + 3*(read v).length = F := by
  obtain ⟨l,r,d,k⟩ := h.locations
  rw [l,r,d,k,atReg_eq h.arrays.args.copies,h.table.read_eq,records_length]
  exact ⟨h.table,rfl,h.stop⟩

theorem positions :
    firstList v = GridSolve.positions B (cold c n) ∧
    secondList v = GridSolve.positions B (hot c n) :=
  ⟨h.arrays.values.1.trans (TurnTable.accepted_eq ..),
    h.arrays.values.2.1.trans (TurnTable.accepted_eq ..)⟩

/-- Every occurrence in either array, even one never used in a hot
trial, contains two strictly positive words with the correct ratio. -/
theorem positive :
    (∀ i, i < (coldPairs B c).length →
      TrialTable.Reference v (firstList v) i (X+2*i)) ∧
    (∀ i, i < (hotPairs B c).length →
      TrialTable.Reference v (secondList v) i (upperBase B c X+2*i)) := by
  have hi := h.high
  obtain ⟨a,b⟩ := TrialTable.layout B c X
  constructor
  · intro i lt
    refine TrialTable.reference (B := B) (d := cold c n) h.arrays.values.1
      h.arrays.coldWords (by omega) ?_ lt
    rw [h.base,Int.toNat_natCast]
    exact a.le.trans (GridFilter.dest_le ..).1
  · intro i lt
    refine TrialTable.reference (B := B) (d := hot c n) h.arrays.values.2.1
      h.arrays.hotWords (by omega) ?_ lt
    rw [h.base,Int.toNat_natCast]
    exact b.le

theorem ordered {α : Type*} (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :
    TurnTable.decode v D H z = NextTurn.ordered (coldPairs B c) (hotPairs B c) (copies c n) D H z := by
  rw [TurnTable.decode,h.table.read_eq,records,requests,NextTurn.ordered]
  conv_rhs =>
    rw [← pair_list h.arrays.coldWords, ← pair_list h.arrays.hotWords]
  simp only [List.map_append,List.map_cons,List.map_flatMap,List.map_replicate,
    List.map_map,List.flatMap_map,Function.comp_def]
  rfl

theorem signed {k : ℕ} (hk : k < atReg v 151) :
    let p := atReg v 150 + 3*k
    let r := TrialTable.slot v k
    265 ≤ p ∧ p+2 < F ∧ v p = (r.kind:ℤ) ∧ v (p+1) = (r.x:ℤ) ∧ v (p+2) = (r.y:ℤ) ∧
    NextTurn.Origin X (coldPairs B c).length (upperBase B c X) (hotPairs B c).length (copies c n) r := by
  obtain ⟨l,r,d,k'⟩ := h.locations
  have hr : k < (records B c X).length := by rw [records_length,← k']; exact hk
  obtain ⟨hi,a,b,e,_⟩ := h.ends
  dsimp only [TrialTable.slot,atReg]
  rw [h.base,Int.toNat_natCast,TurnTable.read_at h.words hr]
  obtain ⟨tag,x,y⟩ := TrialTable.signed_at h.words hr
  exact ⟨by omega,by omega,tag,x,y,h.table.valid _ (List.getElem_mem hr)⟩

end Tables

#print axioms tables
#print axioms Tables.table
#print axioms Tables.physical
#print axioms Tables.positions
#print axioms Tables.positive
#print axioms Tables.ordered
#print axioms Tables.signed

end CVPRelease.TrialStock
