import ExactCVP.ReleaseNextNormWidth

/-! # Decoding the physical result at a frame of the mathematical plan -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open Spine (Frame Context Fits growth)
open WindowStep (decoded)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {sq : Fin n → ℚ} {f : Frame n} {q : ℚ}

/-- A stop has six meaningful words. A proper cut has eight, with no
padding, sign conversion or common-denominator convention at the boundary. -/
def payload (sq : Fin n → ℚ) (f : Frame n) : List ℤ :=
  let i := f.result.index
  [(i : ℤ), ↑f.cut, ↑(Pick.upperCut (f.data sq) f.variance n i).val,
    ↑(Pick.gap (f.data sq) f.variance n i), ↑(PickScan.power n i)] ++
  match f.result.variance with
  | none => [1]
  | some q => [0, q.num, q.den]

theorem payload_length (sq : Fin n → ℚ) (f : Frame n) :
    (payload sq f).length = if f.result.variance = none then 6 else 8 := by
  unfold payload
  cases f.result.variance <;> rfl

/-- All fields are tied to the mathematical frame, including the optional
result. Old words are unconstrained on entry and retained on a stop. -/
structure Payload (sq : Fin n → ℚ) (f : Frame n) (u v : Memory) : Prop where
  words : WordsAt v 50 (payload sq f)
  index : v 50 = (f.result.index : ℤ)
  lower : v 51 = (f.cut : ℤ)
  stop : v 55 = 1 ↔ f.finish = n
  decode : decoded v = f.result.variance
  skipped : f.finish = n → v 56 = u 56 ∧ v 57 = u 57
  proper : ∀ q, f.result.variance = some q →
    v 55 = 0 ∧ PairAt v 56 q ∧ 0 < v 56 ∧ 0 < v 57 ∧ (v 56 : ℚ) / v 57 = q

theorem Output.of_some (out : Output a h C p xs s u v)
    (hq : Pick.afterCut xs s n (Pick.choose xs s n) (cut xs s n) = some q) :
    v 55 = 0 ∧ PairAt v 56 q ∧ 0 < v 56 ∧ 0 < v 57 ∧ (v 56 : ℚ) / v 57 = q := by
  have ht : cut xs s n < n-h := by
    by_contra! ge
    rw [(Pick.afterCut_none_iff ..).mpr ge] at hq
    contradiction
  obtain ⟨val, _, pn, pd, eq⟩ := out.result.some ht
  have e : nextValue xs s ht = q := Option.some.inj (val.symm.trans hq)
  exact ⟨(out.proper ht).1, e ▸ out.pair ht, pn, pd, eq.trans e⟩

theorem Output.payload (ctx : Context sq n f)
    (out : Output a f.start C p (f.data sq) f.variance u v) : Payload sq f u v := by
  have answer : decoded v = f.result.variance := by
    rw [ctx.computed]
    exact out.result.decode
  have flag : v 55 = 1 ↔ f.finish = n := by
    rw [← ctx.terminal, ctx.computed]
    exact out.result.none.symm
  have someAnswer (q : ℚ) (eq : f.result.variance = some q) :
      v 55 = 0 ∧ PairAt v 56 q ∧ 0 < v 56 ∧ 0 < v 57 ∧ (v 56 : ℚ) / v 57 = q := by
    rw [ctx.computed] at eq
    exact out.of_some eq
  have index : f.result.index = Pick.choose (f.data sq) f.variance n := by
    rw [ctx.computed]; rfl
  have lower : f.cut = cut (f.data sq) f.variance n := by
    rw [Frame.cut, ctx.computed]; rfl
  refine ⟨?_, by rw [index]; exact out.saved.index, by rw [lower]; exact out.saved.lo,
    flag, answer, fun hc => out.skipped (out.words.2.1.mp (flag.mpr hc)), someAnswer⟩
  unfold NextNorm.payload
  rw [index, lower]
  cases eq : f.result.variance with
  | none =>
    simp only [List.cons_append, List.nil_append, wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨out.saved.index, out.saved.lo, out.saved.hi, out.saved.gap, out.saved.pow,
      flag.mpr (ctx.terminal.mp eq)⟩
  | some q =>
    obtain ⟨zero, pair, _⟩ := someAnswer q eq
    simp only [List.cons_append, List.nil_append, wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨out.saved.index, out.saved.lo, out.saved.hi, out.saved.gap, out.saved.pow,
      zero, pair.num, pair.den⟩

/-- The interpretation holds for the original unscaled rational image. -/
theorem Output.projector (out : Output a h C p (Pick.suffixData (gsLengthSq A) h) s u v) :
    let r := Projector.step (Projector.image A h) s n
    v 50 = (r.index : ℤ) ∧ v 51 = (r.cut.val : ℤ) ∧ decoded v = r.variance ∧
      ∀ q, r.variance = some q → PairAt v 56 q := by
  have eq : Projector.squares A = gsLengthSq A := funext (Projector.squares_eq A)
  rw [Projector.step_image, eq]
  exact ⟨out.saved.index, out.saved.lo, out.result.decode, fun _ e => (out.of_some e).2.1⟩

theorem Output.record_bits (out : Output a h C p xs s u v) (hn : 0 < n)
    (r : ℕ) (lo : 50 ≤ r) (hi : r ≤ 55) : bits (v r) ≤ growth n := by
  obtain ⟨idx, lower, upper, gap, power, _⟩ := record_sizes hn xs s
  interval_cases r
  · rw [out.saved.index]; exact idx
  · rw [out.saved.lo]; exact lower
  · rw [out.saved.hi]; exact upper
  · rw [out.saved.gap]; exact gap
  · rw [out.saved.pow]; exact power
  · rw [out.result.stop]
    split
    · exact Nat.zero_le _
    · change 1 ≤ _
      unfold growth
      omega

/-- A single ambient bound covers only the meaningful payload, so no
conclusion about a stale denominator is needed at a terminal frame. -/
theorem output_bits {b : ℕ} (ctx : Context sq n f)
    (out : Output a f.start C p (f.data sq) f.variance u v) (hn : 0 < n)
    (width : ∀ q, f.result.variance = some q → Fits (payloadBits n b) q) :
    ∀ r, 50 ≤ r → r < 50+(payload sq f).length → bits (v r) ≤ payloadBits n b := by
  intro r lo hi
  by_cases small : r ≤ 55
  · exact (out.record_bits hn r lo small).trans (payload_growth hn b)
  rw [payload_length] at hi
  cases eq : f.result.variance with
  | none => rw [ite_eq_left eq] at hi; omega
  | some q =>
    rw [eq, ite_eq_right (by simp)] at hi
    have pair := ((out.payload ctx).proper q eq).2.1
    obtain ⟨bn, bd⟩ := pair_fits pair (width q eq)
    rcases (by omega : r = 56 ∨ r = 57) with rfl | rfl <;> assumption

#print axioms payload
#print axioms payload_length
#print axioms Output.of_some
#print axioms Output.payload
#print axioms Output.projector
#print axioms output_bits

end CVPRelease.NextNorm
