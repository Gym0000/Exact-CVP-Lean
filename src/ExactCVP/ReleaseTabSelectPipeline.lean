import ExactCVP.ReleaseTabSelectPasses

/-! One caller execution through both active-count handoffs. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {B : Buffers} {c : Scalars} {p n H L : ℕ} {P : Program} {a : State}
    {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

/-- Witnesses for the actual boundaries at offsets 285, 307, 351, 358
and 441. The scores and the trim log run on precisely the count returned
by the deduplicator. The final charged span is the join of these calls. -/
theorem pipeline
    (l : Allocation (window H p n xs.length (dataWidth c X y xs)) B p n xs.length)
    (h : Input B c X y xs a.mem) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) (limit : a.pc+441 ≤ L) :
    let w := dataWidth c X y xs
    let k := (distinct xs).length
    let r := (answer c A t qSq xs).length
    let f := ScoreRAM.scores X y (distinct xs).get
    let d := params B c xs.length
    let j := ScoreRAM.tableTicks k p n
    let q := TrimRAM.ticks d f n
    ∃ (b m v e z : State) (i g o : ℕ),
      run P i a = PMF.pure b ∧ b.pc = a.pc+285 ∧ Deduped B c X y xs b.mem ∧
      run P g b = PMF.pure m ∧ m.pc = a.pc+307 ∧ Routed B c X y xs m.mem ∧
      m.mem 215 = b.mem 22 ∧ m.mem 200 = ((b.mem 211).toNat.size : ℤ) ∧
      Chunks.Follows P m (ScoreRAM.tableLog B.matrix B.target B.rows.dest B.scores X y
        (distinct xs).get) ∧
      run P j m = PMF.pure v ∧ v.pc = a.pc+351 ∧ Scored B c X y xs v.mem ∧
      run P o v = PMF.pure e ∧ e.pc = a.pc+358 ∧ e.mem 215 = b.mem 22 ∧
      TrimRAM.Input d f e.mem ∧ TrimRAM.Rows B.rows.dest B.out (distinct xs).get e.mem ∧
      Chunks.Follows P e (TrimRAM.trimLog d B.rows.dest B.out f (distinct xs).get) ∧
      run P q e = PMF.pure z ∧ z.pc = a.pc+441 ∧
      SameOutside (residentWrites B k n r) b.mem z.mem ∧
      Edge.ExactRun (window H p n xs.length w) selector a.mem z.mem (i+(g+(j+(o+q))))
        (footprint B xs.length n k r) ∧
      Charged H L p n xs.length w (rate p n w xs.length.size) selector P a z
        (i+(g+(j+(o+q)))) (ticks p n xs.length (DedupPayload.dataWidth xs.get) k)
        (footprint B xs.length n k r) ∧
      Result B c X y A t qSq xs z.mem := by
  have fit := bounds_data c X y xs
  have full := code
  change At P a.pc (fragment ctl (lowered (.seq dedupText residentText)) a.pc) at code
  obtain ⟨b, i, s₁, distinctOut⟩ := segment (L := L) (dedup_run l h fit le_rfl) live
    code.first (by change a.pc+285 ≤ L; omega)
  have pc₁ : b.pc = a.pc+285 := s₁.pc
  have code₂ := s₁.continueAt code
  change At P b.pc (fragment ctl (lowered (.seq prepare
    (.seq ScoreRAM.tableText (.seq (block marginOps) TrimRAM.trimText)))) b.pc) at code₂
  obtain ⟨m, g, s₂, routed⟩ := segment (L := L)
    (prepare_run (w := dataWidth c X y xs) l.toLayout distinctOut.resident le_rfl)
    s₁.live code₂.first (by change b.pc+22 ≤ L; omega)
  have pc₂ : m.pc = b.pc+22 := s₂.pc
  have code₃ := s₂.continueAt code₂
  obtain ⟨v, s₃, scored, scoreLog⟩ := score_segment (L := L) l.toLayout routed fit le_rfl
    s₂.live code₃.first (by omega)
  have pc₃ : v.pc = m.pc+44 := s₃.pc
  have code₄ := s₃.continueAt code₃
  obtain ⟨e, o, s₄, installed, table⟩ := segment (L := L)
    (install_run l.toLayout scored fit le_rfl) s₃.live code₄.first (by change v.pc+7 ≤ L; omega)
  have pc₄ : e.pc = v.pc+7 := s₄.pc
  have code₅ := s₄.continueAt code₄
  obtain ⟨z, s₅, done, trimLog⟩ := filter_segment (L := L) l.toLayout installed table fit
    le_rfl rep s₄.live code₅ (by omega)
  have tail := s₂.seq (s₃.seq (s₄.seq s₅))
  have joined := s₁.seq tail
  have bound := ticks_le p n (distinct_le xs) (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  have hd := distinctOut.resident.header
  exact ⟨b, m, v, e, z, i, g, o, s₁.span.run, pc₁, distinctOut, s₂.span.run, by omega,
    routed, routed.input.args.count.trans hd.count.symm,
    by rw [hd.raw, Int.toNat_natCast, routed.len], scoreLog, s₃.span.run, by omega, scored,
    s₄.span.run, by omega, installed.resident.count.trans hd.count.symm, installed, table,
    trimLog, s₅.span.run, joined.pc, tail.actual.frame, joined.actual,
    joined.charged bound live full, done⟩

#print axioms pipeline

end CVPRelease.TabSelect
