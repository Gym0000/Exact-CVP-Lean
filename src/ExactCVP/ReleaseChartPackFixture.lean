import ExactCVP.ReleaseChartPackWidths

/-! # Realizability of the entry conditions over arbitrary previous memory -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

/-- The caller needs just the flat cache. This is the converse of
CacheRAM.Materialized.flat under positivity of its last word. -/
theorem of_flat {l g : ℕ} {B : Cache l} (pos : 0 < B.denominator)
    (h : WordsAt s g (CacheRAM.words B)) : CacheRAM.Materialized g B s := by
  rw [CacheRAM.words,ShearRAM.words_append,CacheRAM.square_length,ShearRAM.words_append,
    ShearRAM.words_append,ShearRAM.words_append] at h
  simp only [vw,List.length_ofFn] at h
  obtain ⟨es,t,d,p,den⟩ := h
  exact ⟨Edge.tableAt_iff_words.mpr es,Edge.rowAt_iff_words.mpr t,Edge.rowAt_iff_words.mpr d,
    Edge.rowAt_iff_words.mpr p,(wordsAt_cons.mp den).1,pos⟩

private theorem load_words (old : Memory) (g : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u g xs ∧ SameOutside (rg g xs.length) old u := by
  induction xs generalizing g with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u,h,f⟩ := ih (g+1)
    refine ⟨u.update g x,wordsAt_cons.mpr ⟨by simp,fun i => ?_⟩,fun i hi => ?_⟩
    · rw [Finsupp.update_apply,ite_eq_right (by omega : g+1+i.val ≠ g)]
      exact h i
    · rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (by omega : i ≠ g)]
      exact f i (by rw [mem_rg]; omega)

def inputRegs : Finset ℕ := {100,101,102,113,153,154,156,210,212,213}

/-- This is a witness for an input memory, never used by the text. -/
noncomputable def controls (a : Plan d r c) (old : Memory) : Memory :=
  let v := ((old.update 100 d).update 101 r).update 102 a.j
  let w := ((v.update 113 a.F).update 153 (15*d+r : ℕ)).update 154 a.nOrig
  (((w.update 156 c).update 210 a.g).update 212 a.num).update 213 a.den

theorem controls_frame (a : Plan d r c) (old : Memory) :
    SameOutside inputRegs old (controls a old) := by
  intro i hi
  simp only [inputRegs,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp only [controls,Finsupp.update_apply]
  grind

/-- All other registers and all memory outside the old cache are arbitrary.
Even the eventual output words can be chosen by the caller. -/
theorem realize (a : Plan d r c) (C : Cache (15*d+r)) (pos : 0 < C.denominator) (old : Memory) :
    ∃ s, Input a C s ∧ SameOutside (inputRegs ∪ rg a.g (CacheRAM.cells (15*d+r))) old s ∧
      (∀ i ≥ a.F, s i = old i) ∧ (Guest.Clean a.F old → Guest.Clean a.F s) := by
  obtain ⟨u,words,f⟩ := load_words old a.g (CacheRAM.words C)
  rw [CacheRAM.words_length] at f
  have regs := controls_frame a u
  have cache := keepCache (a:=a) (of_flat pos words) regs (by
    intro i hi _
    simp only [inputRegs,Finset.mem_insert,Finset.mem_singleton]
    omega)
  have both := frame_union_trans f regs
  rw [Finset.union_comm] at both
  have clean (i : ℕ) (hi : a.F ≤ i) : controls a u i = old i := by
    refine both _ ?_
    have := a.old
    have := a.front
    simp only [Finset.mem_union,mem_rg,inputRegs,Finset.mem_insert,Finset.mem_singleton]
    omega
  refine ⟨controls a u,⟨cache,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,both,clean,
    fun h i hi => (clean _ hi).trans (h _ hi)⟩ <;>
    simp [controls,Finsupp.update_apply]

#print axioms of_flat
#print axioms realize

end CVPRelease.ChartPack
