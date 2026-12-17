import ExactCVP.ReleaseDigitRAMArithmetic

/-! # Initialization, radix multiplication, and signed digit extraction -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)
open ScoreRAM (Traced)
open Tiny (window leafCount)
open Backsolve (digits)

variable {W : Window} {out n a k p j : ℕ} {m u : Memory}

/-- Register 21 counts down, while 23 and the mathematical index advance.
The two temporary registers 25 and 26 are dead on entry to each iteration. -/
structure Live (k p j : ℕ) (m : Memory) : Prop where
  one : m 20 = 1
  left : m 21 = (k : ℤ)
  radius : m 22 = (window j : ℤ)
  ptr : m 23 = (p : ℤ)
  multiplier : m 24 = factor j
  three : m 27 = 3
  denom : m 220 = (leafCount j : ℤ)

theorem Live.keep (h : Live k p j m)
    (fr : ∀ x ∈ fixed, x ≠ 25 → x ≠ 26 → u x = m x) : Live k p j u :=
  ⟨(fr 20 (by decide) (by decide) (by decide)).trans h.one,
   (fr 21 (by decide) (by decide) (by decide)).trans h.left,
   (fr 22 (by decide) (by decide) (by decide)).trans h.radius,
   (fr 23 (by decide) (by decide) (by decide)).trans h.ptr,
   (fr 24 (by decide) (by decide) (by decide)).trans h.multiplier,
   (fr 27 (by decide) (by decide) (by decide)).trans h.three,
   (fr 220 (by decide) (by decide) (by decide)).trans h.denom⟩

theorem Layout.code (lay : Layout W out n a) : MixedRadix.codeBits n ≤ (W.env 0).width :=
  (le_max_left ..).trans lay.wide

theorem Layout.ordinal (lay : Layout W out n a) : bits (a : ℤ) ≤ (W.env 0).width :=
  (le_max_right ..).trans lay.wide

theorem init_exact (lay : Layout W out n a) (args : Args out n a m) :
    ∃ u, Traced W (block initOps) m u 7 fixed (List.replicate 7 none) ∧ Live n out 0 u := by
  have room := lay.room
  have hn := address_word lay.rank
  have hp := address_word ((Nat.le_add_right ..).trans lay.stop)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have three : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have safe : safeBlock W initOps m := by
    simp [initOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.rank, args.dest, hn, hp, one, three]
    omega
  have frame : writesIn fixed initOps m := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress, mem_fixed]
  refine ⟨_, ⟨ExactRun.ofBlock initOps safe frame, rfl,
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl⟩, ?_⟩
  have w0 : window 0 = 1 := rfl
  have f0 : factor 0 = 1 := rfl
  constructor <;> simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    args.rank, args.dest, w0, f0, leafCount]

theorem radix_exact (i : Fin n) (lay : Layout W out n a) (h : Live k p i.val m) :
    ∃ u, Traced W (block radixOps) m u 3 {25} [none, none, none] ∧
      u 25 = (leafCount (i.val+1) : ℤ) := by
  have room := lay.room
  have b := arithmetic a i
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W radixOps m := by
    simp [radixOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.one, h.radius, h.denom, one,
      b.radius.trans lay.code, b.twice.trans lay.code, b.base.trans lay.code,
      b.denom.trans lay.code]
    omega
  have frame : writesIn {25} radixOps m := by
    simp [radixOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock radixOps safe frame, rfl,
    Observed.ops _ (by simp [radixOps, Named.Op.lower]) rfl⟩, ?_⟩
  simp [radixOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.one, h.radius, h.denom, next_count]

theorem digit_exact (i : Fin n) (lay : Layout W out n a) (h : Live k p i.val m)
    (ord : m 211 = (a : ℤ)) (d : m 25 = (leafCount (i.val+1) : ℤ)) :
    ∃ u, Traced W (block digitOps) m u 3 {26} [none, none, none] ∧
      u 26 = digits n a i := by
  have room := lay.room
  have b := arithmetic a i
  have safe : safeBlock W digitOps m := by
    simp [digitOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.radius, h.denom, ord, d, lay.ordinal,
      b.radius.trans lay.code, b.denom.trans lay.code, b.modulus.trans lay.code,
      b.residue.trans lay.code, b.quotient.trans lay.code]
    omega
  have frame : writesIn {26} digitOps m := by
    simp [digitOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock digitOps safe frame, rfl,
    Observed.ops _ (by simp [digitOps, Named.Op.lower]) rfl⟩, ?_⟩
  simpa [digitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ord, d, h.denom, h.radius] using digit_eq a i

/-- The register holding the old denominator survives both blocks. -/
theorem compute_exact (i : Fin n) (lay : Layout W out n a) (h : Live k p i.val m)
    (ord : m 211 = (a : ℤ)) :
    ∃ u, Traced W (.seq (block radixOps) (block digitOps)) m u 6 fixed
      (List.replicate 6 none) ∧ Live k p i.val u ∧
      u 25 = (leafCount (i.val+1) : ℤ) ∧ u 26 = digits n a i := by
  obtain ⟨v, first, d⟩ := radix_exact i lay h
  have hv : Live k p i.val v := h.keep fun x _ ne _ => first.frame x (by simpa using ne)
  obtain ⟨y, second, z⟩ := digit_exact i lay hv ((first.frame 211 (by decide)).trans ord) d
  have hy : Live k p i.val y := hv.keep fun x _ _ ne => second.frame x (by simpa using ne)
  have path := (first.enlarge (show ({25} : Finset ℕ) ⊆ fixed by decide)).seq
    (second.enlarge (by decide))
  exact ⟨y, path, hy, (second.frame 25 (by decide)).trans d, z⟩

#print axioms init_exact
#print axioms compute_exact

end CVPRelease.DigitRAM
