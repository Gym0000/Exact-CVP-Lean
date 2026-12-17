import ExactCVP.ReleaseAdjCheckPlaced

/-! # Boundary runs from arbitrary caller memory -/

namespace CVPRelease.AdjCheck

open LevelReuse (Cache)
open CacheRAM (Materialized cells words)
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {n a : ℕ} {C : Cache n} {s : Memory}

/-- The flat input contract in the other direction, useful for constructing
fixtures independently of the cache producer. -/
theorem of_words (pos : 0 < C.denominator) (h : WordsAt s a (words C)) : Materialized a C s := by
  rw [words, ShearRAM.words_append, CacheRAM.square_length, ShearRAM.words_append,
    ShearRAM.words_append, ShearRAM.words_append] at h
  simp only [vw,List.length_ofFn] at h
  obtain ⟨tab, target, dg, prev, den⟩ := h
  exact ⟨Edge.tableAt_iff_words.mpr tab, Edge.rowAt_iff_words.mpr target,
    Edge.rowAt_iff_words.mpr dg, Edge.rowAt_iff_words.mpr prev, (wordsAt_cons.mp den).1, pos⟩

private theorem fill (s : Memory) (a : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u a xs ∧ ∀ x, x < a ∨ a + xs.length ≤ x → u x = s x := by
  induction xs generalizing s a with
  | nil => exact ⟨s, wordsAt_nil s a, fun _ _ => rfl⟩
  | cons y ys ih =>
    obtain ⟨u,tail,keep⟩ := ih (s.update a y) (a+1)
    refine ⟨u, wordsAt_cons.mpr ⟨?_, tail⟩, ?_⟩
    · rw [keep a (.inl (Nat.lt_succ_self _))]
      simp
    · intro x hx
      rw [List.length_cons] at hx
      rw [keep x (by omega)]
      simp [Finsupp.update_apply, show x ≠ a by omega]

/-- Every old value in the output, scratch and control cells is possible.
This existential fixture initializes just the inputs. -/
theorem dirty_input (s : Memory) (high : 257 ≤ a) (pos : 0 < C.denominator) :
    ∃ u, Input a C u ∧ ∀ x : ℕ, x ≠ 210 → x ≠ 211 → (x < a ∨ a+cells n ≤ x) → u x = s x := by
  obtain ⟨u,data,keep⟩ := fill ((s.update 210 n).update 211 a) a (words C)
  rw [CacheRAM.words_length] at keep
  refine ⟨u, ⟨?_,?_,of_words pos data⟩,fun x h₁ h₂ hx => ?_⟩
  · rw [keep 210 (.inl (by omega))]
    simp [Finsupp.update_apply]
  · rw [keep 211 (.inl (by omega))]
    simp
  · rw [keep x hx]
    simp [Finsupp.update_apply,h₁,h₂]

theorem zero_runs {C : Cache 0} (high : 257 ≤ a) (h : Input a C s) :
    Runs (window a 0 0) text s 12 writes (fun u => u 220 = 1 ∧ Input a C u) := by
  have fit : Fits 0 C := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨u,path,kept,v,_⟩ := scan_exact (layout high _ _) fit h
  exact path.runs ⟨v.flag,kept⟩

theorem one_runs {C : Cache 1} (high : 257 ≤ a) (h : Input a C s) :
    Runs (window a 1 (cacheBits C)) text s 29 writes (fun u => u 220 = 1 ∧ Input a C u) := by
  obtain ⟨u,path,kept,v,_⟩ := scan_exact (layout high _ _) (cache_fits C) h
  have pass : scan C 1 = true := (scan_all _).mpr (fun i j e => by omega)
  exact path.runs ⟨by rw [v.flag, pass]; rfl,kept⟩

/-- If the previous prefix passed, the comparison ending at the last
row decides the flag. The rejecting branch also writes its exact index. -/
theorem last_pair {C : Cache (n+2)} (high : 257 ≤ a) (h : Input a C s)
    (earlier : scan C (n+1) = true) :
    let j := Fin.last (n+1)
    Runs (window a (n+2) (cacheBits C)) text s (ticks (n+2)) writes (fun u =>
      (gap C j = 0 → u 220 = 1) ∧ (0 < gap C j → u 220 = 0 ∧ u 30 = (j.val : ℤ))) := by
  intro j
  obtain ⟨u,path,_,out,_⟩ := scan_exact (layout high _ _) (cache_fits C) h
  have final : scan C (n+2) = decide (gap C j ≤ 0) := by
    change scan C (j.val+1) = _
    rw [scan_step C j, show scan C j.val = true from earlier, Bool.true_and]
  apply path.runs
  constructor
  · intro tie
    simp [out.flag, final, tie]
  · intro bad
    have fail : scan C (n+2) = false := by simp [final, not_le.mpr bad]
    obtain ⟨i,hi,idx,_,later⟩ := out.witness fail
    have le : j.val ≤ i.val := le_of_not_gt fun lt => (not_le.mpr bad) (later j lt j.isLt)
    have eq : i = j := Fin.ext (by have : j.val = n+1 := rfl; omega)
    exact ⟨by rw [out.flag,fail]; rfl, by rw [idx,eq]⟩

#print axioms of_words
#print axioms dirty_input
#print axioms zero_runs
#print axioms one_runs
#print axioms last_pair
end CVPRelease.AdjCheck
