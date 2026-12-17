import ExactCVP.ReleaseNextNormGuard

/-! # A single returning, charged path for arbitrary input signs and cuts -/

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

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

/-- Duration is determined by the actual winning pair, without evaluating
a pivot or inspecting memory at a full cut. -/
def tailFuel (C : Cache n) (h : ℕ) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ) :=
  if ht : cut xs s n < n-h then
    let r := raw C h p xs s ht
    armFuel r.num r.den
  else 1

def fuel (C : Cache n) (h : ℕ) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ) :=
  WindowStep.fuel xs s n + tailFuel C h p xs s

def ticks (C : Cache n) (h : ℕ) (p : Fraction) :=
  WindowStep.ticks n h + (20 + 12 * (7 * allowance C h p + 5))

theorem fuel_le (hn : 0 < n) (C : Cache n) (h : ℕ) (p : Fraction)
    (xs : Fin (n-h) → ℚ) (s : ℚ) : fuel C h p xs s ≤ ticks C h p := by
  apply Nat.add_le_add (WindowStep.fuel_le ..)
  unfold tailFuel
  split
  · rename_i ht
    exact armFuel_le (raw_bits (WindowStep.tight 0 h C p) (Pick.choose_min xs s hn).2.1 ht).2
  · omega

/-- Output of just the guard and the scalar call. At a stop the entire
memory is the one returned by the original call. -/
structure Reduced (C : Cache n) (h : ℕ) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (v z : Memory) : Prop where
  stop : cut xs s n = n-h → z = v
  pair : ∀ ht : cut xs s n < n-h, PairAt z 56 (nextValue xs s ht)
  gcd : ∀ ht : cut xs s n < n-h,
    let r := raw C h p xs s ht
    z 33 = (Int.gcd r.num r.den : ℤ)

theorem guard_exact (l : Room W a h C p H) (out : WindowStep.Output a h C p xs s u v) :
    Exact W guardPair v (tailFuel C h p xs s) scratch (Reduced C h p xs s v) := by
  unfold tailFuel
  split
  · rename_i ht
    obtain ⟨flag, px, pd, wx, wd, eq⟩ := raw_ready l out ht
    have wide : 12*H+5 ≤ (W.env 0).width := by have := l.word; omega
    obtain ⟨z, path, pair, gcd⟩ := proper_trace l.layout.room flag px pd wx wd wide eq
    have words : v 56 = (raw C h p xs s ht).num ∧ v 57 = (raw C h p xs s ht).den :=
      out.pair ht
    rw [words.1, words.2] at path gcd
    exact ⟨z, path.steps, ⟨fun e => (ht.ne e).elim, fun _ => pair, fun _ => gcd⟩,
      path.frame, path.writes⟩
  · rename_i no
    have flag : v 55 = 1 := by rw [out.result.stop, ite_eq_right no]
    have path := (stop_trace l.layout.room flag).mono (Finset.empty_subset scratch)
    exact ⟨v, path.steps, ⟨fun _ => rfl, fun ht => (no ht).elim, fun ht => (no ht).elim⟩,
      path.frame, path.writes⟩

/-- The paid search word order, the original ABI, and the strengthened
canonical successor contract all refer to the final physical memory. -/
structure Output (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ)
    (s : ℚ) (u z : Memory) : Prop where
  input : Input a h C p z
  saved : PickLoop.Saved xs s n (Pick.choose xs s n) z
  result : WindowStep.Result xs s n z
  skipped : cut xs s n = n-h → z 56 = u 56 ∧ z 57 = u 57
  pair : ∀ ht : cut xs s n < n-h, PairAt z 56 (nextValue xs s ht)
  gcd : ∀ ht : cut xs s n < n-h,
    let r := raw C h p xs s ht
    z 33 = (Int.gcd r.num r.den : ℤ)
  least : ∀ i, 1 ≤ i → i ≤ Pick.count n → z 53 ≤ (Pick.gap xs s n i : ℤ)
  first : ∀ i, 1 ≤ i → i < Pick.choose xs s n → z 53 < (Pick.gap xs s n i : ℤ)

theorem fraction_value (q : ℚ) : (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q := by
  rw [Int.cast_natCast, Rat.num_div_den]

theorem output_of_reduced {w : Memory} (high : 257 ≤ a)
    (before : WindowStep.Output a h C p xs s u v)
    (fr : SameOutside scratch v w) (red : Reduced C h p xs s v w) :
    Output a h C p xs s u w := by
  have keep (i : ℕ) (hi : 50 ≤ i ∧ i ≤ 55) : w i = v i :=
    fr i (by simp only [scratch, Finset.mem_insert, Finset.mem_singleton]; omega)
  have ans := before.chosen.answer
  have win := ans.saved
  have stop := keep 55 (by decide)
  refine ⟨before.chosen.input.frame high (fr.mono scratch_sub),
    ⟨(keep _ (by decide)).trans win.index, (keep _ (by decide)).trans win.lo,
      (keep _ (by decide)).trans win.hi, (keep _ (by decide)).trans win.gap,
      (keep _ (by decide)).trans win.pow⟩,
    ⟨stop.trans before.result.stop, by rw [stop]; exact before.result.none, ?_⟩,
    fun hc => by rw [red.stop hc]; exact before.skipped hc, red.pair, red.gcd, ?_, ?_⟩
  · intro ht
    let q := nextValue xs s ht
    obtain ⟨some, pos, _⟩ := before.result.some ht
    have num : w 56 = q.num := (red.pair ht).num
    have den : w 57 = (q.den : ℤ) := (red.pair ht).den
    rw [num, den]
    exact ⟨some, pos, Rat.num_pos.mpr pos, Int.natCast_pos.mpr q.den_pos, fraction_value q⟩
  · rw [keep 53 (by decide)]
    exact ans.least
  · rw [keep 53 (by decide)]
    exact ans.first

theorem Output.words (out : Output a h C p xs s u v) :
    WordsAt v 50 (PickLoop.resultWords xs s n) ∧
    (v 55 = 1 ↔ cut xs s n = n-h) ∧
    WindowStep.decoded v = Pick.afterCut xs s n (Pick.choose xs s n) (cut xs s n) := by
  refine ⟨?_, ?_, out.result.decode⟩
  · simp only [PickLoop.resultWords, wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨out.saved.index, out.saved.lo, out.saved.hi, out.saved.gap, out.saved.pow⟩
  · rw [← out.result.none, Pick.afterCut_none_iff]
    exact ⟨fun h => le_antisymm (WindowStep.cut_le ..) h, fun e => e.ge⟩

theorem Output.proper (out : Output a h C p xs s u v) (ht : cut xs s n < n-h) :
    let q := nextValue xs s ht
    v 55 = 0 ∧ v 56 = q.num ∧ v 57 = (q.den : ℤ) ∧
      0 < v 56 ∧ 0 < v 57 ∧ Nat.Coprime (v 56).natAbs (v 57).natAbs ∧
      (v 56 : ℚ) / v 57 = q := by
  intro q
  obtain ⟨_, _, px, pd, eq⟩ := out.result.some ht
  have pair := out.pair ht
  refine ⟨by rw [out.result.stop, ite_eq_left ht], pair.num, pair.den, px, pd, ?_, eq⟩
  rw [pair.num, show v 57 = (q.den : ℤ) from pair.den]
  exact q.reduced

theorem exact_run (l : Room W a h (cache D X y) p H)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    let C := cache D X y
    let xs := Pick.suffixData (gsLengthSq A) h
    Exact W text u (fuel C h p xs s) writes (Output a h C p xs s u) := by
  intro C xs
  apply (WindowStep.exact_run l rep full hn high hh hs val x).seq (Finset.Subset.refl _) scratch_sub
  intro v _ out
  obtain ⟨z, steps, red, fr, pre⟩ := guard_exact l out
  exact ⟨z, steps, output_of_reduced high out fr red, fr, pre⟩

theorem runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    let C := cache D X y
    let xs := Pick.suffixData (gsLengthSq A) h
    Runs (window a h C p) text u (ticks C h p) writes (Output a h C p xs s u) :=
  (exact_run (WindowStep.tight ..) rep full hn high hh hs val x).runs.mono
    (Finset.Subset.refl _) (fuel_le hn ..) (fun _ _ out => out)

#print axioms fuel
#print axioms ticks
#print axioms fuel_le
#print axioms guard_exact
#print axioms Output.words
#print axioms Output.proper
#print axioms exact_run
#print axioms runs

end CVPRelease.NextNorm
