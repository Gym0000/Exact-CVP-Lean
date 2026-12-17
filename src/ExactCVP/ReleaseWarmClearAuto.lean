import ExactCVP.ReleaseWarmClearPacked

/-! # Entry points with all field widths inferred from the public instance -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (Bases packed)
open Spec (cvpBits)

variable {s : Memory} {b k m n f p : ℕ} {d : Bases} {W : Window} {P : Program} {x : State}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem fit_mono {q : ℚ} (h : WarmTargets.Fits b q) (le : b ≤ k) : WarmTargets.Fits k q :=
  ⟨h.1.trans le, h.2.trans le⟩

theorem warm_mono (h : WarmTargets.Result d b B t w s) (le : b ≤ k) :
    WarmTargets.Result d k B t w s := by
  have half : WarmTargets.halfBits n b ≤ WarmTargets.halfBits n k := by
    unfold WarmTargets.halfBits WarmTargets.accBits
    gcongr
  have full : WarmTargets.width n b ≤ WarmTargets.width n k := by
    unfold WarmTargets.width; omega
  exact ⟨h.regs, h.input, h.left, h.right, fun i => fit_mono (h.leftBits i) full,
    fun i => fit_mono (h.rightBits i) half⟩

/-- This bound is used exclusively in the analysis. A caller need not
show that the warm result's b also covered every input matrix field. -/
def inferred (b : ℕ) (B : Basis m n) (t : Fin m → ℚ) := max b (cvpBits B t).length

theorem inferred_fields (b : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    ∀ i j, WarmTargets.Fits (inferred b B t) (B i j) :=
  fun i j => fit_mono ((WarmTargets.field_widths B t).matrix i j) (le_max_right ..)

/-- Drop the enlarged analysis bound from the postcondition, retaining
the exact original width certificates and original tape labels. -/
theorem restore_bound (h : WarmTargets.Result d b B t w s) {u : Memory}
    (out : Result d f k B t w u) : Result d f b B t w u :=
  ⟨⟨out.warm.regs, out.warm.input, out.warm.left, out.warm.right, h.leftBits, h.rightBits⟩,
    out.height, out.next, out.shift, out.left, out.right⟩

theorem automatic (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) :
    let H := window f m n (inferred b B t)
    ∃ u, ExactRun H text s u (ticks m n) (footprint f m n) ∧ Result d f b B t w u := by
  obtain ⟨u, path, out⟩ := warm_clear_exact place alloc
    (warm_mono h (show b ≤ inferred b B t from le_max_left ..)) (inferred_fields b B t) height free
  exact ⟨u, path, restore_bound h out⟩

/-- An actual packed return and the lower address bound alone suffice.
All the input arrays and cursor equations are projections of the return. -/
theorem packed_auto (low : 257 < p) (h : WarmTargets.Result (packed p m n) b B t w s) :
    let f := WarmTargets.limit p m n
    let H := window f m n (inferred b B t)
    Runs H packedText s (4+ticks m n) (packedWrites f m n) (Result (packed p m n) f b B t w) ∧
    PrefixIn packedText s (4+ticks m n) (packedWrites f m n) ∧
    ∀ (Q : Program) (a : State), a.mem = s → a.halted = false →
      At Q a.pc (TapeRAM.image packedText a.pc) →
      ∃ z, CacheRAM.Charged H Q a z packedText 297 (4+ticks m n) (packedWrites f m n)
          (Result (packed p m n) f b B t w) ∧
        DenomRAM.Billed Q a z (4+ticks m n) := by
  intro f H
  obtain ⟨u, path, out⟩ := packed_exact low
    (warm_mono h (show b ≤ inferred b B t from le_max_left ..)) (inferred_fields b B t)
  have result := restore_bound h out
  refine ⟨path.runs result, path.writes, ?_⟩
  rintro Q a rfl live here
  obtain ⟨z, done⟩ := CacheRAM.charge path result packed_size live here
  exact ⟨z, done, QueryRAM.billed path packed_clean live here done.deterministic done.live⟩

/-- Starting before sampling, even the target widths come from the
canonical fields. The initial tape and both output areas can be dirty. -/
theorem packed_sampled (low : 257 < p)
    (regs : WarmTargets.Regs x.mem (packed p m n) n m)
    (data : WordsAt x.mem p (fractions (rows B) ++ fractions (List.ofFn t)))
    (free : x.mem 213 = (WarmTargets.limit p m n : ℤ))
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image sampled x.pc)) :
    let f := WarmTargets.limit p m n
    ∃ μ, Sampled P x f f (cvpBits B t).length (packed p m n) B t μ := by
  obtain ⟨mat, tgt⟩ := WarmTargets.words_split.mp data
  rw [raw_length, ← matrix_end] at tgt
  rw [OutStream.fractions_rows_eq_qm] at mat
  exact sampled_law (WarmTargets.packed_layout low m n (cvpBits B t).length) le_rfl
    (WarmTargets.packed_apart p m n) (WarmTargets.field_widths B t) regs mat tgt free live here

#print axioms automatic
#print axioms packed_auto
#print axioms packed_sampled

end CVPRelease.WarmClear
