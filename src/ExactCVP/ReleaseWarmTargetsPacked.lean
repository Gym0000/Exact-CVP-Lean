import ExactCVP.ReleaseWarmTargetsFields
import ExactCVP.ReleaseWarmTargetsTape

/-!
# A contiguous instance of the ABI

Starting at any p ≥ 258 one can put B, t, the tape and the two answers
back to back. No extra high cells are used. Empty intervals share endpoints.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

def packed (p m n : ℕ) : Bases :=
  ⟨p+2*n*m+2*m, p, p+2*n*m, p+2*n*m+2*m+n, p+2*n*m+2*m+n+2*m⟩

def limit (p m n : ℕ) := p + 2*n*m + 6*m + n

variable {p m n b : ℕ} {s : Mem} {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem packed_layout (low : 257 < p) (m n b : ℕ) :
    Layout (window (limit p m n) n b) (packed p m n) m n := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, .inl le_rfl, ?sep⟩
  case sep =>
    apply Finset.disjoint_left.mpr
    intro i src dst
    simp only [inputWords, outputWords, packed, Finset.mem_union, mem_rg] at src dst
    omega
  all_goals simp only [packed, window, limit]; omega

theorem packed_apart (p m n : ℕ) : TapeApart (packed p m n) m n := by
  apply Finset.disjoint_left.mpr
  intro i src dst
  simp only [packed, Finset.mem_union, mem_rg] at src dst
  omega

theorem packed_fields (mat : WordsAt s p (fractions (rows B) ++ fractions (List.ofFn t)))
    (tape : TapeRAM.Resident s (p+2*n*m+2*m) w) : Inputs s (packed p m n) B t w := by
  obtain ⟨left, right⟩ := words_split.mp mat
  rw [Wire.fractions_length, Wire.rows_length B, show 2*(m*n) = 2*n*m by ring] at right
  exact ⟨(matrix_words ..).mpr left, (array_words ..).mpr right, tape⟩

theorem packed_result (out : Result (packed p m n) b B t w s) :
    WordsAt s (p+2*n*m+2*m+n) (fractions (List.ofFn (queries B t w).1) ++
      fractions (List.ofFn (queries B t w).2)) := by
  apply OutStream.words_append ((array_words ..).mp out.left)
  rw [Wire.fractions_length, List.length_ofFn]
  exact (array_words ..).mp out.right

/-- The input field bound may be inferred from the public encoding. It is
used for accounting only, and the program has no width register. -/
theorem packed_runs (low : 257 < p) (regs : Regs s (packed p m n) n m)
    (data : WordsAt s p (fractions (rows B) ++ fractions (List.ofFn t)))
    (tape : TapeRAM.Resident s (p+2*n*m+2*m) w) :
    let b := (cvpBits B t).length
    Runs (window (limit p m n) n b) targets s (ticks m n b)
      (writes (p+2*n*m+2*m+n) (p+2*n*m+2*m+n+2*m) m)
      (fun z => Result (packed p m n) b B t w z ∧
        WordsAt z (p+2*n*m+2*m+n) (fractions (List.ofFn (queries B t w).1) ++
          fractions (List.ofFn (queries B t w).2))) := by
  intro b
  apply (targets_runs (packed_layout low m n b) le_rfl (field_widths B t) regs
    (packed_fields data tape)).result
  exact fun _ _ out => ⟨out, packed_result out⟩

#print axioms packed_runs
#print axioms packed_apart

end CVPRelease.WarmTargets
