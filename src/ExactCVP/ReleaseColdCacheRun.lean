import ExactCVP.ReleaseColdCacheReturn

/-! # Exact execution, the permanent frame and the physical result -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u v : Memory}

/-- Protect the old allocation and the new clean tail at every tick. -/
structure Frame (f m n : ℕ) (s v : Memory) : Prop where
  high : ∀ i, 257 ≤ i → i < f → v i = s i
  tail : ∀ i, finish f m n ≤ i → v i = s i
  stable : ∀ i, held i → i ≠ 220 → i ≠ 224 → i ≠ 231 → v i = s i
  clean : Guest.Clean (finish f m n) v

theorem frame (h : Input p q f B t s) (fr : SameOutside (writes f m n) s v) :
    Frame f m n s v := by
  have hf := h.high
  have endp := finish_eq f m n
  have tail (i : ℕ) (hi : finish f m n ≤ i) : v i = s i :=
    fr _ (by rw [mem_writes]; omega)
  refine ⟨fun _ _ _ => fr _ (by rw [mem_writes]; omega), tail, ?_,
    fun i hi => (tail i hi).trans (h.clean i (by omega))⟩
  intro i keep _ _ _
  unfold held at keep
  exact fr _ (by rw [mem_writes]; omega)

/-- Both representations of this instance coexist at return. The input
record refers to the new cursor, and the full trial header is restored. -/
structure Output (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s v : Memory) : Prop
    extends Returned f m n s v, Chart f B t v, Frame f m n s v where
  low : ∀ i, held i → v i = s i
  resident : Input p q (finish f m n) B t v

theorem result (h : Input p q f B t s) (fr : SameOutside (writes f m n) s v)
    (ret : Returned f m n s v) (built : Chart f B t v) : Output p q f B t s v := by
  have mem := frame h fr
  have keep (i : ℕ) (hi : held i) : v i = s i := by
    by_cases own : i = 220 ∨ i = 224 ∨ i = 231
    · rcases own with rfl | rfl | rfl
      · exact ret.scale
      · exact ret.moves
      · exact ret.height
    exact mem.stable i hi (by omega) (by omega) (by omega)
  have room : f ≤ finish f m n := by rw [finish_eq]; omega
  refine ⟨ret, built, mem, keep, (keep 240 (by unfold held; decide)).trans h.rank,
    (keep 241 (by unfold held; decide)).trans h.rows, ret.scale.trans h.scale,
    (keep 221 (by unfold held; decide)).trans h.matrixPtr,
    (keep 222 (by unfold held; decide)).trans h.targetPtr, ret.cursor, h.matrixHigh,
    h.targetHigh, h.matrixEnd.trans room, h.targetEnd.trans room, ?_, ?_, mem.clean⟩
  · intro i j
    have := h.matrixHigh
    have := h.matrixEnd
    have := Edge.flat_bound i j
    exact (mem.high _ (by omega) (by omega)).trans (h.matrix i j)
  · intro i
    have := h.targetHigh
    have := h.targetEnd
    exact (mem.high _ (by omega) (by omega)).trans (h.target i)

/-- Arbitrary signed saved words and an otherwise unrestricted temporary bank. -/
theorem execute (h : Input p q f B t s) (full : LinearIndependent ℚ B.col)
    (hw : width B t s ≤ w) :
    ∃ v, ExactRun (window f m n w) text s v (ticks m n) (writes f m n) ∧ Output p q f B t s v := by
  obtain ⟨a, first, ready⟩ := prepare_exact h w hw
  obtain ⟨b, middle, saved, done⟩ := full_exact h full hw ready
  obtain ⟨v, last, ret⟩ := close_exact h hw saved done
  have path : ExactRun (window f m n w) text s v (ticks m n) (writes f m n) :=
    (first.enlarge Finset.subset_union_left).seq
      ((middle.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
        (last.enlarge (Finset.subset_union_right.trans Finset.subset_union_right)))
  exact ⟨v, path, result h path.frame ret (Chart.of_close h.high done last.frame)⟩

theorem runs (h : Input p q f B t s) (full : LinearIndependent ℚ B.col) :
    Runs (window f m n (width B t s)) text s (ticks m n) (writes f m n) (Output p q f B t s) ∧
      PrefixIn text s (ticks m n) (writes f m n) := by
  obtain ⟨_, path, out⟩ := execute h full le_rfl
  exact ⟨path.runs out, path.writes⟩

/-- The consumer can recover both bases and the common denominator
entirely from the returned register bank. -/
theorem Output.read (out : Output p q f B t s v) :
    GramRAM.Packed v (v 226).toNat (columns B t) (rhs B t) ∧
    CacheRAM.Materialized (v 227).toNat (LevelReuse.prepare B t) v ∧
    WordsAt v (v 227).toNat (CacheRAM.words (LevelReuse.prepare B t)) ∧
    v (CacheRAM.denominator (v 227).toNat n) = v 220 ∧
    v 220 = (CVPBase.Distance.denominator B t : ℤ) ∧ Guest.Clean (v 212).toNat v := by
  rw [out.cols, out.cachePtr, out.cursor, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨out.packed, out.toChart.cache, out.toChart.cache.flat,
    out.canonical.trans out.resident.scale.symm,
    out.resident.scale.trans (congrArg Nat.cast (Twice.inputDen_eq B t)), out.clean⟩

#print axioms frame
#print axioms result
#print axioms execute
#print axioms runs
#print axioms Output.read
end CVPRelease.ColdCache
