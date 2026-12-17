import ExactCVP.ReleaseSpineRAMRuns

/-!
# Readback from physical memory

These observers specify the result of the program. No decoding operation is
part of the loop's instruction set. An optional successor is obtained from
the next record's actual input pair, with no access beyond the last record.
-/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LevelReuse (Cache)
open PickScan (Fraction)
open NextNorm (pack)
open Spine (Frame plan)

variable {n a d : ℕ} {s : ℚ} {p : Fraction} {v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {f : Frame n} {fs : List (Frame n)}

def readInput (v : ℕ → ℤ) (d : ℕ) : Fraction := ⟨v (d+1), v (d+2)⟩

def readSuccessor (v : ℕ → ℤ) (d : ℕ) : Option Fraction :=
  if v (d+5) = 1 then none else some (readInput v (d+6))

/-- All represented variances are positive. Taking both magnitudes also
handles the negative over negative encoding without changing the stored row. -/
def value (p : Fraction) := Pick.fraction p.num.natAbs p.den.natAbs

theorem value_eq (pos : 0 < s) (val : (p.num : ℚ) / p.den = s) : value p = s := by
  have nz : p.den ≠ 0 := by
    intro eq
    rw [eq, Int.cast_zero, div_zero] at val
    exact pos.ne val
  rw [value, Pick.fraction_eq _ _ (Int.natAbs_pos.mpr nz), ← Int.cast_natCast,
    Int.natCast_natAbs, Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs, ← abs_div, val, abs_of_pos pos]

theorem value_pack (pos : 0 < s) : value (pack s) = s :=
  value_eq pos (NextNorm.fraction_value _)

/-- Clamping gives a total interpretation even for malformed descriptors.
On the produced array the actual local cut already satisfies the bound. -/
def rebuild (n h : ℕ) (s : ℚ) (i k : ℕ) (next : Option ℚ) : Frame n :=
  let cut : Fin (n-h+1) := if hk : k < n-h+1 then ⟨k,hk⟩ else ⟨n-h, Nat.lt_succ_self _⟩
  ⟨h, s, i, cut, next⟩

def readFrame (n : ℕ) (v : ℕ → ℤ) (d : ℕ) : Frame n :=
  rebuild n (v d).toNat (value (readInput v d)) (v (d+3)).toNat (v (d+4)).toNat
    ((readSuccessor v d).map value)

def firstAddress (v : ℕ → ℤ) := (v 217).toNat - 6*(v 218).toNat
def backAddress (v : ℕ → ℤ) (i : ℕ) := (v 217).toNat - 6*(i+1)

/-- Both list observers require only the returned memory and the rank.
The rank is also preserved in 205. -/
def readPlan (n : ℕ) (v : ℕ → ℤ) : List (Frame n) :=
  List.ofFn fun i : Fin (v 218).toNat => readFrame n v (top (firstAddress v) i.val)

def readBackwards (n : ℕ) (v : ℕ → ℤ) : List (Frame n) :=
  List.ofFn fun i : Fin (v 218).toNat => readFrame n v (backAddress v i.val)

theorem rebuild_eq (f : Frame n) :
    rebuild n f.start f.variance f.result.index f.cut f.result.variance = f := by
  have bound : f.cut < n-f.start+1 := f.result.cut.isLt
  rw [rebuild, dite_eq_left bound]
  rfl

theorem row_fields (row : WordsAt v d (record f p)) :
    v d = (f.start : ℤ) ∧ v (d+1) = p.num ∧ v (d+2) = p.den ∧
    v (d+3) = (f.result.index : ℤ) ∧ v (d+4) = (f.cut : ℤ) ∧
    v (d+5) = if f.result.variance.isSome then 0 else 1 := by
  simp only [record, wordsAt_cons, wordsAt_nil, and_true] at row
  exact row

theorem read_input (row : WordsAt v d (record f p)) : readInput v d = p := by
  obtain ⟨_, num, den, _⟩ := row_fields row
  rw [readInput, num, den]

theorem Stored.adjacent (rows : Stored v d p fs) (tr : Spine.Trace sq n fs)
    (i : ℕ) (hi : i < fs.length) (h : fs[i].result.variance ≠ none) :
    ∃ hj : i+1 < fs.length, Spine.Follows fs[i] fs[i+1] ∧
      readInput v (top d i+6) = pack fs[i+1].variance := by
  have hj : i+1 < fs.length := by
    by_contra! ge
    obtain ⟨last, endEq, _, _, stop⟩ := tr.terminal
    have eq : fs[i] = last := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hi, ← endEq, List.getLast?_eq_getElem?,
        show fs.length - 1 = i by omega]
    exact h (eq.symm ▸ stop)
  have input := read_input (rows (i+1) hj)
  rw [top_succ, actual, ite_eq_right (Nat.succ_ne_zero i)] at input
  exact ⟨hj, tr.chain.getElem i hj, input⟩

theorem Stored.successor (rows : Stored v d p fs) (tr : Spine.Trace sq n fs)
    (i : ℕ) (hi : i < fs.length) :
    readSuccessor v (top d i) = fs[i].result.variance.map pack := by
  have flag := (row_fields (rows i hi)).2.2.2.2.2
  rw [readSuccessor, flag]
  cases e : fs[i].result.variance with
  | none => rfl
  | some q =>
    obtain ⟨hj, edge, input⟩ := rows.adjacent tr i hi (by rw [e]; simp)
    have eq := Option.some.inj (e.symm.trans edge.variance)
    rw [input, eq]
    rfl

theorem read_frame (row : WordsAt v d (record f p)) (val : value p = f.variance)
    (pos : ∀ q, f.result.variance = some q → 0 < q)
    (succ : readSuccessor v d = f.result.variance.map pack) : readFrame n v d = f := by
  obtain ⟨start, _, _, idx, cut, _⟩ := row_fields row
  have eq : (f.result.variance.map pack).map value = f.result.variance := by
    cases e : f.result.variance with
    | none => rfl
    | some q => exact congrArg some (value_pack (pos q e))
  rw [readFrame, start, read_input row, val, idx, cut, succ, eq, Int.toNat_natCast,
    Int.toNat_natCast, Int.toNat_natCast, rebuild_eq]

theorem Output.first (out : Output a d sq s C p v) : firstAddress v = d := by
  rw [firstAddress, out.cursor, out.count, Int.toNat_natCast, Int.toNat_natCast, top]
  omega

theorem Output.back (out : Output a d sq s C p v) (i : ℕ) (hi : i < (plan sq s n).length) :
    backAddress v i = top d ((plan sq s n).length - 1 - i) := by
  rw [backAddress, out.cursor, Int.toNat_natCast, top, top]
  omega

theorem Output.at_index (out : Output a d sq s C p v) (tr : Spine.Trace sq n (plan sq s n))
    (val : (p.num : ℚ) / p.den = s) (i : ℕ) (hi : i < (plan sq s n).length) :
    readFrame n v (top d i) = (plan sq s n)[i] := by
  have pos := (tr.context _ (List.getElem_mem hi)).positive
  refine read_frame (out.rows i hi) ?_ ?_ (out.rows.successor tr i hi)
  · apply value_eq pos
    unfold actual
    split
    · rename_i e
      subst i
      have head : (plan sq s n)[0] = Spine.call sq 0 s n := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hi, ← List.head?_eq_getElem?, Spine.head_plan]
      rw [head]
      exact val
    · exact NextNorm.fraction_value _
  · intro q eq
    obtain ⟨hj, edge, _⟩ := out.rows.adjacent tr i hi (by rw [eq]; simp)
    rw [Option.some.inj (eq.symm.trans edge.variance)]
    exact (tr.context _ (List.getElem_mem hj)).positive

theorem Output.readback (out : Output a d sq s C p v) (tr : Spine.Trace sq n (plan sq s n))
    (val : (p.num : ℚ) / p.den = s) :
    readPlan n v = plan sq s n ∧ readBackwards n v = (plan sq s n).reverse := by
  constructor
  · rw [readPlan, out.count, Int.toNat_natCast, out.first]
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_ofFn]
    exact out.at_index tr val i hi
  · rw [readBackwards, out.count, Int.toNat_natCast]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have h : i < (plan sq s n).length := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_reverse]
    simp only [out.back i h]
    exact out.at_index tr val _ _

/-- Recover the reusable, normalized pair for the next call from the record
at the next higher address. The terminal bit exactly marks the last row. -/
theorem Output.link (out : Output a d sq s C p v) (tr : Spine.Trace sq n (plan sq s n))
    (i : ℕ) (hi : i < (plan sq s n).length) :
    let fs := plan sq s n
    let r := top d i
    (v (r+5) = 1 ↔ i+1 = fs.length) ∧ (v (r+5) = 1 ↔ fs[i].finish = n) ∧
    readSuccessor v r = fs[i].result.variance.map pack ∧
    ∀ hj : i+1 < fs.length, v (r+5) = 0 ∧ v (r+6) = (fs[i].finish : ℤ) ∧
      v (r+7) = fs[i+1].variance.num ∧ v (r+8) = (fs[i+1].variance.den : ℤ) ∧
      fs[i].result.variance = some fs[i+1].variance ∧ fs[i+1].remaining < fs[i].remaining := by
  intro fs r
  have flag := (row_fields (out.rows i hi)).2.2.2.2.2
  have ctx := tr.context _ (List.getElem_mem hi)
  have stop : v (r+5) = 1 ↔ fs[i].result.variance = none := by
    rw [flag]
    cases (plan sq s n)[i].result.variance <;> simp
  have next (hj : i+1 < fs.length) := tr.chain.getElem i hj
  refine ⟨stop.trans ?_, stop.trans ctx.terminal, out.rows.successor tr i hi, fun hj => ?_⟩
  · constructor
    · intro h
      by_contra ne
      have e := (next (by change i < fs.length at hi; omega)).variance
      rw [h] at e; contradiction
    · intro h
      by_contra no
      obtain ⟨lt, _⟩ := out.rows.adjacent tr i hi no
      exact lt.ne h
  · have edge := next hj
    have eq := row_fields (out.rows (i+1) hj)
    rw [top_succ, actual, ite_eq_right (Nat.succ_ne_zero _)] at eq
    refine ⟨?_, eq.1.trans (congrArg Nat.cast edge.start), eq.2.1, eq.2.2.1,
      edge.variance, edge.rank_drop⟩
    rw [flag, edge.variance]
    rfl

#print axioms value
#print axioms rebuild
#print axioms firstAddress
#print axioms backAddress
#print axioms readInput
#print axioms readSuccessor
#print axioms readFrame
#print axioms readPlan
#print axioms readBackwards
#print axioms Output.readback
#print axioms Output.link

end CVPRelease.SpineRAM
