import ExactCVP.ReleaseTabSelectAdjacent

/-! Joining placed calls while retaining their intermediate machine states. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

/-- A returning component of the same caller run. -/
structure Segment (W : Window) (L : ℕ) (t : Text) (P : Program) (a z : State)
    (j cap : ℕ) (E : Finset ℕ) : Prop where
  actual : Edge.ExactRun W t a.mem z.mem j E
  bound : j ≤ cap
  pc : z.pc = a.pc + (lowered t).size
  live : z.halted = false
  span : Span W L P a z j

variable {W : Window} {L : ℕ} {t b : Text} {P : Program} {a v z : State}
    {i j cap cost : ℕ} {E F : Finset ℕ}

theorem segment_exact {m : Memory} (e : Edge.ExactRun W t a.mem m i E)
    (bound : i ≤ cap) (live : a.halted = false)
    (code : At P a.pc (fragment ctl (lowered t) a.pc)) (limit : a.pc+(lowered t).size ≤ L) :
    ∃ v, Segment W L t P a v i cap E ∧ v.mem = m := by
  obtain ⟨v, same, pc, running, spans⟩ := e.steps a rfl
  exact ⟨v, ⟨by rw [same]; exact e, bound, pc, running live, spans P live code L limit⟩, same⟩

theorem segment {post : Memory → Prop} (h : Runs W t a.mem cap E post)
    (live : a.halted = false) (code : At P a.pc (fragment ctl (lowered t) a.pc))
    (limit : a.pc+(lowered t).size ≤ L) :
    ∃ v i, Segment W L t P a v i cap E ∧ post v.mem := by
  obtain ⟨m, i, steps, bound, result, frame, pre⟩ := h
  obtain ⟨v, path, same⟩ := segment_exact ⟨steps, frame, pre⟩ bound live code limit
  exact ⟨v, i, path, same.symm ▸ result⟩

theorem Segment.seq (first : Segment W L t P a v i cap E)
    (next : Segment W L b P v z j cost F) :
    Segment W L (.seq t b) P a z (i+j) (cap+cost) (E ∪ F) := by
  refine ⟨(first.actual.enlarge Finset.subset_union_left).seq
    (next.actual.enlarge Finset.subset_union_right), Nat.add_le_add first.bound next.bound,
    ?_, next.live, first.span.join next.span⟩
  rw [next.pc, first.pc]
  exact Nat.add_assoc ..

theorem Segment.placed (part : Segment W L t P a v i cap E)
    (live : a.halted = false) (code : At P a.pc (fragment ctl (lowered t) a.pc)) :
    DistinctRows.Placed W L t P a v i cap E := by
  have prefixIn := part.actual.writes
  have wr := prefixIn P a rfl live code
  exact ⟨part.bound, part.span.run, part.pc, part.live, part.span, part.span.time,
    part.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ part.bound) _),
    part.actual.frame, prefixIn, wr, wr.frame⟩

theorem Segment.charged {H p n u w perRow : ℕ}
    (part : Segment (window H p n u w) L t P a v i cap E)
    (budget : cap ≤ (u+1)*perRow) (live : a.halted = false)
    (code : At P a.pc (fragment ctl (lowered t) a.pc)) :
    Charged H L p n u w perRow t P a v i cap E := by
  have steps := part.bound.trans budget
  refine ⟨part.placed live code, steps, ?_, ?_⟩
  · rw [← window_width]
    exact part.span.prefix
  · rw [cost_eq]
    exact part.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ steps) _)

/-- The continuation fetch begins at the actual PC of the first return. -/
theorem Segment.continueAt (part : Segment W L t P a v i cap E)
    (code : At P a.pc (fragment ctl (lowered (.seq t b)) a.pc)) :
    At P v.pc (fragment ctl (lowered b) v.pc) := by
  rw [part.pc]
  exact code.second

#print axioms segment
#print axioms Segment.seq
#print axioms Segment.charged

end CVPRelease.TabSelect
