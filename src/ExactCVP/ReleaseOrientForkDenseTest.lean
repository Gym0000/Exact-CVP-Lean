import ExactCVP.ReleaseOrientForkTests

/-! # Concrete dense execution at PC 1 and dirty sparse allocation -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

namespace Test

/-- One column and no ambient rows. Both lists and the bit vector share
the zero-filled input. The first free word is immediately after Y. -/
noncomputable def overflow : Request 0 1 :=
  ⟨⟨7,1⟩, 0, 0, fun _ => false, [0], List.replicate 512 0,
    258, 258, 258, 770, 258, 258⟩

noncomputable def dirty : Memory :=
  Finsupp.single 20 999 + Finsupp.single 209 (-37) + Finsupp.single 210 43 +
    Finsupp.single 217 (-23) + Finsupp.single 225 (2^180) + Finsupp.single 256 (-91) +
    Finsupp.single 139 17 + Finsupp.single 140 19 + Finsupp.single 199 23 +
    Finsupp.single 257 29 + Finsupp.single 770 39 + Finsupp.single 771 (-51) +
    Finsupp.single 772 72 + Finsupp.single 773 (2^100)

theorem high_zero (i : ℕ) (lo : 258 ≤ i) (away : i < 770 ∨ 774 ≤ i) : dirty i = 0 := by
  simp (disch := omega) only [dirty, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right, zero_add]

private theorem zeros (v : ℕ) (i : Fin (List.replicate v (0 : Coeff 1)).length) (j : Fin 1) :
    (0 : ℤ) = (List.replicate v (0 : Coeff 1)).get i j := by simp

theorem over_input : Raw overflow (load overflow dirty) := by
  have zero (i : ℕ) (lo : 258 ≤ i) (hi : i < 770) : load overflow dirty i = 0 :=
    (outside _ _ _ (by omega)).trans (high_zero i lo (.inl hi))
  refine ⟨by decide, ?_, regs .., ?_, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · constructor <;> constructor <;> simp only [overflow, Request.u, Request.v, List.length_replicate] <;> decide
  · intro i j
    change Fin 1 at i
    fin_cases i
    fin_cases j
    exact zero 258 le_rfl (by decide)
  · intro i j
    have hi : i.val < 512 := by simpa only [overflow, List.length_replicate] using i.isLt
    change load overflow dirty (258+i.val*1+j.val) = _
    rw [zero _ (by omega) (by omega)]
    exact zeros 512 i j
  · intro j
    fin_cases j
    exact zero 258 le_rfl (by decide)

theorem dirty_words :
    load overflow dirty 209 = -37 ∧ load overflow dirty 217 = -23 ∧ load overflow dirty 225 = 2^180 ∧
    load overflow dirty 770 = 39 ∧ load overflow dirty 772 = 72 ∧ Guest.Clean 774 (load overflow dirty) := by
  have ok : Guest.Clean 774 (load overflow dirty) :=
    fun i hi => (outside _ _ _ (by omega)).trans (high_zero _ (by omega) (.inr hi))
  refine ⟨?_, ?_, ?_, ?_, ?_, ok⟩ <;> rw [outside _ _ _ (by decide)] <;> simp [dirty]

/-- Both orders exceed their meter by at least one. The dense slot
overwrites two dirty flags, leaves their missing payloads alone and
returns a total zero coefficient at 774. No sparse table can be assumed. -/
theorem placed_timeout (Z : Program) (T : ℕ → ℕ) :
    let s := start (load overflow dirty)
    ∃ y, Call overflow Timeout.slot 0 311 (Timeout.budget overflow 1) Z T
        (host Timeout.slot) s (PMF.pure ⟨0, y, 65⟩) ∧
      run (host Timeout.slot) 65 s = PMF.pure y ∧ y.pc = 311 ∧ y.halted = false ∧
      y.mem 216 = 0 ∧ y.mem 217 = 774 ∧ y.mem 225 = 775 ∧ y.mem 774 = 0 ∧
      Guest.Clean 775 y.mem ∧ y.mem 139 = 17 ∧ y.mem 140 = 19 ∧ y.mem 199 = 23 ∧
      y.mem 257 = 29 ∧ overflow.law Z T = PMF.pure 0 := by
  intro s
  have size : overflow.v = 512 := List.length_replicate
  have big : Meter.limit overflow.c 1 < overflow.u+overflow.v := by rw [size]; decide
  have large : overflow.cutoff < overflow.count := by rw [Request.count, size]; decide
  obtain ⟨y, call, path, pc, live, flag, ptr, top, ans, tail, _, keep⟩ :=
    Timeout.closed (s := s) (L := 311) over_input big large
      dirty_words.2.2.2.2.2 rfl (here Timeout.slot) le_rfl Z T
  have value : y.mem 774 = 0 := by
    rw [read, ptr, Int.toNat_natCast] at ans
    exact congrFun ans 0
  have law := call.stage.law.symm
  rw [PMF.pure_map] at law
  refine ⟨y, call, path, pc, live, flag, ptr, top, value, tail, ?_, ?_, ?_, ?_, law⟩
  · rw [keep.bank _ (by decide) (by decide)]
    change load overflow dirty 139 = 17
    rw [outside _ _ _ (by decide)]; simp [dirty]
  · rw [keep.bank _ (by decide) (by decide)]
    change load overflow dirty 140 = 19
    rw [outside _ _ _ (by decide)]; simp [dirty]
  · rw [keep.bank _ (by decide) (by decide)]
    change load overflow dirty 199 = 23
    rw [outside _ _ _ (by decide)]; simp [dirty]
  · rw [keep.high _ (by decide) (by decide)]
    change load overflow dirty 257 = 29
    rw [outside _ _ _ (by decide)]; simp [dirty]

noncomputable def stale : Memory :=
  Finsupp.single 19 38 + Finsupp.single 21 (-2025) + Finsupp.single 209 (-77) +
    Finsupp.single 210 (-1) + Finsupp.single 215 (-5) + Finsupp.single 225 (-6) +
    Finsupp.single 262 71 + Finsupp.single 263 (-77) + Finsupp.single 264 91 +
    Finsupp.single 265 18 + Finsupp.single 266 (2^200)

theorem stale_tie (Z : Program) (T : ℕ → ℕ) (cap : Caps) :
    let s := start (entry xs ys stale)
    s.mem 266 = 2^200 ∧ s.mem 209 = -77 ∧
    ∃ y, Call (sample xs ys) coin 3 305 cap Z T (host coin) s
        (PMF.pure ⟨(sample xs ys).choice, y, 228⟩) ∧
      y.mem 217 = 266 ∧ y.mem 225 = 267 ∧ y.mem 266 = -5 ∧ y.mem 19 = 38 ∧
      Guest.Clean 267 y.mem := by
  intro s
  have clean : Guest.Clean 267 stale := by
    intro i hi
    simp (disch := omega) only [stale, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right, zero_add]
  obtain ⟨_, y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ptr, top,
    ans, old, _, _, _, high, ok⟩ := placed_tie stale
  refine ⟨?_, ?_, y, ok clean cap Z T, ptr, top, ans, ?_, fun i hi => (high _ hi).trans (clean i hi)⟩
  · change entry xs ys stale 266 = _
    rw [tail _ _ _ _ (by decide)]; simp [stale]
  · change entry xs ys stale 209 = _
    rw [entry, outside _ _ _ (by decide)]
    simp [data, Finsupp.update_apply, stale]
  · rw [old]; simp [stale]

#print axioms over_input
#print axioms dirty_words
#print axioms placed_timeout
#print axioms stale_tie

end Test

end CVPRelease.OrientFork

