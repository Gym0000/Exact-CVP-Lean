import ExactCVP.ReleaseScoreRAMSchedule

/-! # Every indirect operand at every physical prefix -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open Chunks (Access indirect)
open Edge (loopLog_all)

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

/-- All indirect reads originate in the entry state. The original contents
of the destination never enter the computation. -/
def Allowed (W : Window) (s : Memory) (p q r out w : ℕ) (X : IntTable m n)
    (v : Fin m → ℤ) (Z : IntTable u n) : Option Access → Prop
  | none => True
  | some (.read a b) =>
    258 ≤ a ∧ a < W.hi ∧ s a = b ∧ bits b ≤ w ∧ a ∉ rg out u ∧
      (a ∈ rg p (m*n) ∨ a ∈ rg q m ∨ a ∈ rg r (u*n))
  | some (.write a b) =>
    258 ≤ a ∧ a < W.hi ∧ bits b ≤ scoreWidth w m n ∧
      ∃ i : Fin u, a = out+i.val ∧ b = score X v (Z i)

/-- A predicate on entries of the scalar log only needs to cover these
three families of loads. -/
theorem coreLog_all {ok : Option Access → Prop} {z : Fin n → ℤ}
    (no : ok none)
    (mx : ∀ i j, ok (some (.read (p+i.val*n+j.val) (X i j))))
    (tv : ∀ i, ok (some (.read (q+i.val) (v i))))
    (cz : ∀ j, ok (some (.read (r+j.val) (z j)))) :
    ∀ a ∈ coreLog p q r X v z, ok a := by
  rw [coreLog, List.forall_mem_append]
  refine ⟨by simp [no], loopLog_all no ?_ _ _⟩
  intro i
  rw [rowLog, List.forall_mem_append, List.forall_mem_append, dotLog, List.forall_mem_append]
  refine ⟨by simp [no], ⟨by simp [no], loopLog_all no ?_ _ _⟩, by simp [residualLog, no, tv i]⟩
  intro j
  simp [termLog, no, mx i j, cz j]

theorem tableLog_allowed (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s) (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z) :
    ∀ a ∈ tableLog p q r out X v Z, Allowed W s p q r out w X v Z a := by
  have no : Allowed W s p q r out w X v Z none := trivial
  rw [tableLog, List.forall_mem_append]
  refine ⟨by simp [no], loopLog_all no ?_ _ _⟩
  intro k
  let i := k.rev
  change ∀ a ∈ cellLog p q r out X v Z i, _
  rw [cellLog, List.forall_mem_append]
  have put : Allowed W s p q r out w X v Z (some (.write (out+i.val) (scores X v Z i))) :=
    ⟨(lay.slot i).1, (lay.slot i).2, score_bits hx hv (hz i), i, rfl, rfl⟩
  refine ⟨coreLog_all no ?_ ?_ ?_, by simp [putLog, no, put]⟩
  · intro j l
    have mem := Edge.row_mem p j l
    have high := lay.xHigh
    have upper := lay.xEnd
    have := mem_rg.mp mem
    exact ⟨by omega, by omega, h.xs j l, hx j l, Finset.disjoint_left.mp lay.xFree mem, .inl mem⟩
  · intro j
    have mem : q+j.val ∈ rg q m := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
    have high := lay.vHigh
    have upper := lay.vEnd
    exact ⟨by omega, by omega, h.vs j, hv j, Finset.disjoint_left.mp lay.vFree mem, .inr (.inl mem)⟩
  · intro l
    have mem := Edge.row_mem r i l
    have high := lay.zHigh
    have upper := lay.zEnd
    have := mem_rg.mp mem
    exact ⟨by omega, by omega, h.zs i l, hz i l, Finset.disjoint_left.mp lay.zFree mem,
      .inr (.inr mem)⟩

theorem table_indirect_safe (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s) (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (tableProgram a.pc)) :
    ∀ k < tableTicks u m n, ∀ b ∈ (run P k a).support,
      Allowed W s p q r out w X v Z (indirect b.mem P[b.pc]?) := by
  obtain ⟨_, tr, _⟩ := table_exact lay h hx hv hz wide
  intro k hk b hb
  have lt : k < (tableLog p q r out X v Z).length := by rw [tr.length]; exact hk
  rw [tr.accesses P a mem live code k lt b hb]
  exact tableLog_allowed lay h hx hv hz _ (List.getElem_mem lt)

theorem score_indirect_safe {z : Fin n → ℤ} (lay : Layout W p q r m n)
    (h : ScoreInput p q r X v z s) (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (scoreProgram a.pc)) :
    ∀ k < scoreTicks m n, ∀ b ∈ (run P k a).support, ∀ e,
      indirect b.mem P[b.pc]? = some e →
        ∃ c, e = .read c (s c) ∧ 258 ≤ c ∧ c < W.hi ∧ bits (s c) ≤ w ∧
          (c ∈ rg p (m*n) ∨ c ∈ rg q m ∨ c ∈ rg r n) := by
  let ok := fun o : Option Access => ∀ e, o = some e →
    ∃ c, e = .read c (s c) ∧ 258 ≤ c ∧ c < W.hi ∧ bits (s c) ≤ w ∧
      (c ∈ rg p (m*n) ∨ c ∈ rg q m ∨ c ∈ rg r n)
  have no : ok none := by intro e he; cases he
  have all : ∀ a ∈ scoreLog p q r X v z, ok a := by
    rw [scoreLog, List.forall_mem_append]
    refine ⟨by simp [no], coreLog_all no ?_ ?_ ?_⟩
    · intro i j e he
      have cell := Edge.row_mem p i j
      have := mem_rg.mp cell
      have := lay.xHigh
      have := lay.xEnd
      refine ⟨p+i.val*n+j.val, ?_, by omega, by omega, ?_, .inl cell⟩
      · rw [h.xs i j]
        exact (Option.some.inj he).symm
      · rw [h.xs i j]
        exact hx i j
    · intro i e he
      have := lay.vHigh
      have := lay.vEnd
      refine ⟨q+i.val, ?_, by omega, by omega, ?_, .inr (.inl (mem_rg.mpr (by omega)))⟩
      · rw [h.vs i]
        exact (Option.some.inj he).symm
      · rw [h.vs i]
        exact hv i
    · intro j e he
      have := lay.zHigh
      have := lay.zEnd
      refine ⟨r+j.val, ?_, by omega, by omega, ?_, .inr (.inr (mem_rg.mpr (by omega)))⟩
      · rw [h.zs j]
        exact (Option.some.inj he).symm
      · rw [h.zs j]
        exact hz j
  obtain ⟨_, tr, _⟩ := score_exact lay h hx hv hz wide
  intro k hk b hb
  have lt : k < (scoreLog p q r X v z).length := by rw [tr.length]; exact hk
  rw [tr.accesses P a mem live code k lt b hb]
  exact all _ (List.getElem_mem lt)

#print axioms table_indirect_safe
#print axioms score_indirect_safe

end CVPRelease.ScoreRAM
