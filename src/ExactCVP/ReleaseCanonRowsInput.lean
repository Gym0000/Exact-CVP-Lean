import ExactCVP.ReleaseCanonRowsLoop

/-! # Recovering both copy sources from the actual completed flag -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

def vector (t : Fin m → ℚ) := Spec.fractions (List.ofFn t)

theorem vector_length (t : Fin m → ℚ) : (vector t).length = 2*m := by
  rw [vector, Input.fractions_length, List.length_ofFn]

noncomputable def fieldWidth (A : Basis m n) (t : Fin m → ℚ) :=
  max (Grid.entryBits A) (GridRAM.widest (vector t))

theorem vector_width :
    GridRAM.widest (vector t) ≤ w ↔ ∀ i, bits (t i).num ≤ w ∧ (t i).den.size ≤ w := by
  rw [GridRAM.widest_le]
  constructor
  · intro h i
    have mem := List.mem_ofFn.mpr (show ∃ j, t j = t i from ⟨i,rfl⟩)
    exact ⟨h _ (List.mem_flatMap.mpr ⟨t i,mem,by simp⟩),
      h ((t i).den : ℤ) (List.mem_flatMap.mpr ⟨t i,mem,by simp⟩)⟩
  · intro h b hb
    simp only [vector, Spec.fractions, List.mem_flatMap, List.mem_ofFn] at hb
    obtain ⟨_,⟨i,rfl⟩,hb⟩ := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (h i).1
    · exact (h i).2

theorem fits (h : fieldWidth A t ≤ w) : DenomRAM.Fits w (DenomRAM.pairs A t) := by
  obtain ⟨hg, ht⟩ := max_le_iff.mp h
  apply DenomRAM.pairs_fit _ (vector_width.mp ht)
  intro i j
  exact ⟨(Grid.entry_bounds A i j).1.trans hg, (Grid.entry_bounds A i j).2.trans hg⟩

theorem field_bound (rep : GramRebase.Represents X y D A t)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) : fieldWidth A t ≤ w := by
  refine max_le (BasisGrid.entry_bound rep small denBits) (vector_width.mpr ?_)
  intro i
  have rel : (y i : ℚ) = D * t i :=
    (GramInteger.cast_apply y i).trans (congrFun rep.vector i)
  have eq : (y i : ℚ) / (D : ℚ) = t i := by
    rw [rel, mul_comm, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr rep.pos.ne')]
  rw [← eq]
  exact LinftySVP.Implementation.FractionNormalize.canonical_width _ _ rep.pos w
    (small.2 i) denBits

theorem env_data (m n w f : ℕ) (h : 0 < m) :
    w ≤ ((window f m n w).env 0).width := by
  have : w ≤ (m*n+m)*w := Nat.le_mul_of_pos_left _ (by omega)
  apply le_trans _ (ColumnRAM.env_width _)
  change _ ≤ width m n w
  unfold width
  omega

theorem env_payload (f : ℕ) (h : fieldWidth A t ≤ w) :
    DenomRAM.payload (DenomRAM.pairs A t) ≤ ((window f m n w).env 0).width := by
  apply (DenomRAM.payload_le (fits h)).trans
  apply le_trans _ (ColumnRAM.env_width _)
  change DenomRAM.workBits _ _ ≤ width m n w
  unfold DenomRAM.workBits width
  omega

theorem room (f m n w : ℕ) :
    f + (2+2*(m*n)) + 2*m + (m*n+m) + m + n = (window f m n w).hi := by
  change _ = nextFree f m n + n
  rw [nextFree, zeros_eq, score_eq]
  omega

theorem basis_width (f : ℕ) (h : fieldWidth A t ≤ w) :
    ∀ b ∈ Spec.basisFields A, bits b ≤ ((window f m n w).env 0).width := by
  have cap := room f m n w
  intro b hb
  change b ∈ (m : ℤ) :: (n : ℤ) :: GridRAM.fields A at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact address_word (by omega)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact address_word (by omega)
  have pos := List.length_pos_of_mem hb
  rw [GridRAM.fields_length] at pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at pos
  have small : GridRAM.widest (GridRAM.fields A) ≤ w :=
    (GridRAM.fields_bits A).le.trans (max_le_iff.mp h).1
  exact (GridRAM.widest_le.mp small b hb).trans (env_data m n w f hm)

theorem target_width (f : ℕ) (h : fieldWidth A t ≤ w) :
    ∀ b ∈ vector t, bits b ≤ ((window f m n w).env 0).width := by
  intro b hb
  have pos := List.length_pos_of_mem hb
  rw [vector_length] at pos
  exact (GridRAM.widest_le.mp (max_le_iff.mp h).2 b hb).trans (env_data m n w f (by omega))

/-- A local interface for linking. All facts, including the temporary
save bounds, follow from the public Grid and Payload contracts below. -/
structure Entry (p d f w : ℕ) (A : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  rows : s 230 = (m : ℤ)
  cols : s 231 = (n : ℤ)
  basis : s 234 = (p : ℤ)
  original : s 250 = (d : ℤ)
  frontier : s 239 = (f : ℤ)
  one : s 254 = 1
  zero : s 255 = 0
  high : 257 < p
  oldHigh : 257 < d
  endBasis : p+QueryRAM.count m n ≤ f
  endWire : d+Input.fieldCount m n ≤ f
  current : WordsAt s p (Spec.basisFields A)
  rhs : WordsAt s (d+QueryRAM.count m n) (vector t)
  clean : Guest.Clean f s
  bound : fieldWidth A t ≤ w
  backup : ∀ i ∈ saved, bits (s i) ≤ ((window f m n w).env 0).width

theorem Entry.highFree (h : Entry p d f w A t s) : 257 < f := by
  have := h.high
  have := h.endBasis
  omega

theorem header_tail (old : WordsAt s d (Input.fields B t)) :
    WordsAt s (d+QueryRAM.count m n) (vector t) := by
  rw [Input.fields] at old
  have h := (Wire.basisFields_length B).trans (show 2 + 2*(m*n) = QueryRAM.count m n from rfl)
  rw [← h]
  intro i
  have hi : (Spec.basisFields B).length + i.val <
      (Spec.basisFields B ++ vector t).length := by simp
  rw [List.get_eq_getElem]
  simpa only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, Nat.add_assoc, vector] using old ⟨_,hi⟩

variable {U : Tiny.Change n} {b : Memory} {r : ℕ}

theorem of_grid (lay : Layout (cvpBits B t).length m n a)
    (res : BasisGrid.Result c (cvpBits B t).length a X y D A r b s)
    (pay : BasisGrid.Payload B t a X U s) (hw : fieldWidth A t ≤ w) :
    Entry (BasisGrid.fieldBase a m n) (SafeStart.a (cvpBits B t).length)
      (BasisGrid.frontier a m n (Grid.entryBits A)) w A t s := by
  let f := BasisGrid.frontier a m n (Grid.entryBits A)
  have off := BasisGrid.gridBase_eq a m n
  have endp : BasisGrid.gridBase a m n ≤ f := Nat.le_add_right ..
  have high := BasisGrid.field_high lay
  have old : 258 ≤ SafeStart.a (cvpBits B t).length := (SafeStart.beyond _).1
  refine ⟨res.input.args.rows, res.input.args.cols, res.input.args.dest,
    res.header.source, res.profile.next, res.header.one, res.header.zero, high, old,
    off.ge.trans endp, ?_, res.canonical.fields, header_tail pay.original, res.clean, hw, ?_⟩
  · have eq : SafeStart.a (cvpBits B t).length + (Input.fields B t).length =
        SafeStart.free (cvpBits B t).length m n := SafeStart.free_eq B t _
    rw [← Input.fields_length B t, eq]
    have := lay.consumed
    have := ProjectRows.original_end lay
    rw [BasisGrid.frontier_eq]
    omega
  · intro i hi
    have cap := room f m n w
    simp only [saved, Finset.mem_insert, Finset.mem_singleton] at hi
    change _ ≤ ((window f m n w).env 0).width
    rcases hi with rfl | rfl | rfl | rfl
    · rw [res.grid.header.seed, Setup.bits_nat, Nat.size_pow]
      apply le_trans _ (ColumnRAM.env_width _)
      change _ ≤ width m n w
      have mono : GridRAM.exponent m n (Grid.entryBits A) ≤ GridRAM.exponent m n w := by
        unfold GridRAM.exponent Grid.denomBits
        have hg := (max_le_iff.mp hw).1
        gcongr
      unfold width
      omega
    · rw [res.grid.args.rows]
      exact address_word (by omega)
    · rw [res.grid.args.src]
      unfold QueryRAM.count at off
      exact address_word (by omega)
    · rw [res.grid.args.dest]
      exact address_word (by omega)

#print axioms field_bound
#print axioms of_grid

end CVPRelease.CanonRows
