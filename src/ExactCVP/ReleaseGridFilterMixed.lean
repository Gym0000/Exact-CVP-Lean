import ExactCVP.ReleaseGridFilterExtremes

/-! # Compaction at exact threshold equality across a failed row -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

/-- For any positive rank divisible by 16, construct the three real
inputs from the basis. The first and third search results meet the
threshold at equality. The middle search discards no columns and
its width must be skipped. All three runs use the same code site. -/
theorem mixed_run (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (eq : n = 16*d) (dirty : Memory) (pc : ℕ) (here : At P pc (program pc)) :
    let p := 257+CacheRAM.cells n
    let b := p+6
    let C := cache D X y
    ∃ big tiny s z, lower A big = 16*d ∧ lower A tiny = 0 ∧
      s.pc = pc ∧ s.halted = false ∧
      Input 257 C p b d [big,tiny,big] s.mem ∧
      Placed 257 C A p b d [big,tiny,big] P s z (pc+158) ∧
      run P (fuel A d [big,tiny,big]) s = PMF.pure z ∧
      z.mem 115 = 2 ∧ z.mem 212 = ((b+4 : ℕ) : ℤ) ∧
      WordsAt z.mem b (pack [big,big]) ∧
      (∀ i, b+4 ≤ i → z.mem i = dirty i) := by
  intro p b C
  obtain ⟨big,tiny,pb,pt,hit,miss⟩ := extreme_widths full hn
  have yes : keep A d big = true := keep_iff.mpr (by omega)
  have no : ¬keep A d tiny = true := mt keep_iff.mp (by omega)
  have chosen : accepted A d [big,tiny,big] = [big,big] := by
    rw [accepted_cons, accepted_cons, accepted_cons, piece, piece,
      ite_eq_left yes, ite_eq_right no]
    rfl
  have positive : Positive [big,tiny,big] := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact pb
    · exact pt
    · exact pb
  obtain ⟨u, input, _, preserve⟩ := dirty_input dirty 257 le_rfl C rep.pos d 0 [big,tiny,big]
  let s : State := { LinftySVP.Algorithm.init u with pc := pc }
  have high : 257 ≤ p := Nat.le_add_right ..
  have layout : Layout 257 p b n [big,tiny,big].length :=
    ⟨le_rfl, high, Nat.le_add_right p 6, le_rfl⟩
  obtain ⟨z, go⟩ := placed (s := s) rep full hn layout positive input rfl
  have paid := go P here _ le_rfl
  have out := paid.result
  refine ⟨big, tiny, s, z, hit.trans eq, miss, rfl, rfl, input, paid,
    paid.execution.span.run, ?_, ?_, ?_, ?_⟩
  · rw [out.count, chosen]; rfl
  · rw [out.frontier, chosen]; rfl
  · rw [← chosen]; exact out.table
  · intro i hi
    have safe : dest A b d [big,tiny,big] ≤ i := by rw [dest, chosen]; exact hi
    have hv : z ∈ (run P (fuel A d [big,tiny,big]) s).support := by
      rw [paid.execution.span.run]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    have kept := (paid.preserved le_rfl hv).2.2.2.2.2.2 i safe
    have hb : 257 ≤ b := layout.high
    exact kept.trans (preserve i (by simp; omega) (.inr (show b ≤ i by omega)))

#print axioms mixed_run

end CVPRelease.GridFilter
