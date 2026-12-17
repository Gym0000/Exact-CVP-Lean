import ExactCVP.ReleaseBasisGridRows

/-! # Paid identity and canonical basis fields

The preparation fragment computes all three addresses from the transpose
return and the rank. It includes the forward unit writer. The query then
performs the integer product with the resident identity and normalizes every
entry against the scale in 235. No wire or guest execution is involved.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

theorem field_high (lay : Layout L m n a) : 257 < fieldBase a m n := by
  have := row_high lay
  have := rows_end a m n
  have := unit_start a m n
  have := unit_end a m n
  omega

theorem grid_high (lay : Layout L m n a) : 257 < gridBase a m n :=
  (field_high lay).trans_le (by rw [gridBase_eq]; exact Nat.le_add_right ..)

theorem prepare_room (a : Bases) (m n w : ℕ) :
    BatchSetup.p (afterRows a m n) m n n ≤ (window a m n w).hi := by
  change fieldBase a m n + QueryRAM.count m n ≤ frontier a m n w
  rw [← gridBase_eq]
  exact Nat.le_add_right ..

theorem query_layout (lay : Layout L m n a) (w : ℕ) :
    QueryRAM.Layout (window a m n w) (rowBase a m n) (unitBase a m n) (fieldBase a m n) m n := by
  have hl := row_high lay
  have hr := (rows_end a m n).trans (unit_start a m n)
  have hu := unit_end a m n
  have hf : fieldBase a m n + QueryRAM.count m n ≤ (window a m n w).hi := prepare_room ..
  exact ⟨by omega, by omega, by omega, by omega, by omega, hf,
    apart_disjoint (.inl (by omega)), apart_disjoint (.inl hu)⟩

theorem query_width (m n w : ℕ) :
    QueryRAM.width m n w ≤ width m n w := by
  have := QueryRAM.width_poly m n w
  unfold width
  omega

/-- The identity square and the canonical field interval are the only high
writes in this stage. The gaps left by the batch layout are untouched. -/
theorem normalize_keep (lay : Layout L m n a)
    (fr : SameOutside (normalizeWrites a m n) s u) (i : ℕ)
    (where_ : 239 ≤ i ∧ i ≤ 255 ∨ 257 ≤ i ∧ i < unitBase a m n ∨
      unitBase a m n + n*n ≤ i ∧ i < fieldBase a m n ∨ gridBase a m n ≤ i) :
    u i = s i := by
  have := row_high lay
  have := rows_end a m n
  have := unit_start a m n
  have := unit_end a m n
  rw [gridBase_eq] at where_
  apply fr
  simp only [normalizeWrites, Finset.mem_union, BatchSetup.mem_prepare, BatchSetup.beginWrites,
    BatchSetup.linkWrites, Finset.mem_insert, Finset.mem_singleton, QueryRAM.mem_writes]
  change ¬ ((_ ∨ _ ∨ unitBase a m n ≤ i ∧ i < unitBase a m n + n*n ∨ _) ∨ _)
  omega

theorem normalize_preserved (lay : Layout L m n a)
    (fr : SameOutside (normalizeWrites a m n) s u) : Preserved a s u := by
  have := rowBase_eq a m n
  have := rows_end a m n
  have := unit_start a m n
  exact ⟨fun i lo hi => normalize_keep lay fr i (by omega),
    fun i lo hi => normalize_keep lay fr i (by omega)⟩

/-- The paid intermediate return. Register 204 points immediately beyond
the last canonical denominator. Registers 230 through 235 and both signed
input tables of the query are still live. -/
structure Fields (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (w : ℕ) (s u : Memory) : Prop extends Original c L a X y D s u where
  input : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n) D (rows X) 1 u
  canonical : QueryRAM.Output (fieldBase a m n) w A u
  next : u 204 = (gridBase a m n : ℤ)
  clean : Guest.Clean (gridBase a m n) u

theorem Fields.words (h : Fields c L a X y D A w s u) :
    WordsAt u (rowBase a m n) (Spec.rows (rows X)) ∧
    WordsAt u (unitBase a m n) (Spec.rows (1 : MatVec.Mat n n)) ∧
    WordsAt u (fieldBase a m n) (Spec.basisFields A) :=
  ⟨Edge.tableAt_iff_words.mp h.input.left, Edge.tableAt_iff_words.mp h.input.right,
    h.canonical.fields⟩

theorem normalize_runs (h : Start c L a X y D A t w s)
    (r : RowResult c L a X y D A s u) :
    Runs (window a m n w) normalizeText u
      (BatchSetup.prepareTicks n + QueryRAM.ticks m n w)
      (normalizeWrites a m n) (Fields c L a X y D A w s) := by
  have lay := query_layout h.layout w
  apply (BatchSetup.prepare_runs r.entry (prepare_room a m n w)).seq
  rintro b pre ⟨inp, _, _⟩
  have fit : Edge.FitsTable w (rows X) := fun i j => h.small.1 j i
  apply (QueryRAM.identity_run lay inp.input r.entry.rep h.rep.pos h.denBits fit
    (query_width m n w)).result
  rintro z fr ⟨out, data⟩
  have total : SameOutside (normalizeWrites a m n) u z := pre.union_trans fr
  refine ⟨r.toOriginal.keep h.layout (normalize_preserved h.layout total), data, out, ?_, ?_⟩
  · rw [gridBase_eq, (lay.preserved fr).1 204 (by decide) (by decide)]
    exact inp.dest
  · intro i top
    rw [normalize_keep h.layout total i (.inr (.inr (.inr top)))]
    have := unit_start a m n
    have := unit_end a m n
    rw [gridBase_eq] at top
    exact r.entry.clean i (by omega)

theorem field_runs (h : Start c L a X y D A t w s) :
    Runs (window a m n w) fieldText s (fieldTicks m n w) (fieldWrites a m n)
      (Fields c L a X y D A w s) :=
  (row_runs h).1.seq fun _ _ r => normalize_runs h r

/-- The normalization prefix can be linked on its own. -/
theorem field_placed {P : Program} {x : State} (h : Start c L a X y D A t w x.mem)
    (live : x.halted = false) (site : At P x.pc (GramRAM.code fieldText x.pc)) :
    ∃ z k, QueryRAM.Returned (window a m n w) P x z fieldText k (fieldTicks m n w)
        (fieldWrites a m n) ∧ Fields c L a X y D A w x.mem z.mem ∧
      run P k x = PMF.pure z ∧ z.pc = x.pc + 238 ∧ z.halted = false ∧
      Guest.Clean (z.mem 204).toNat z.mem := by
  obtain ⟨z, k, ret, f⟩ := QueryRAM.place (field_runs h) field_clean live site
  exact ⟨z, k, ret, f, ret.law, ret.pc, ret.live, by rw [f.next, Int.toNat_natCast]; exact f.clean⟩

#print axioms field_high
#print axioms grid_high
#print axioms prepare_room
#print axioms query_width
#print axioms normalize_preserved
#print axioms query_layout
#print axioms normalize_keep
#print axioms Fields.words
#print axioms normalize_runs
#print axioms field_runs
#print axioms field_placed

end CVPRelease.BasisGrid
