import ExactCVP.ReleaseSpineLawTransfer

/-!
# The adjacent physical records

The observations below use the count and cursor in the returned memory.
In particular the lower address is the source of the squared selection
scale. A signed, unreduced pair at that address is interpreted as stored.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open Spine (Frame Follows Context plan)
open Projector (Problem)

open LinftySVP.Algorithm (Memory)
open SpineRAM (Output readBackwards readFrame readPlan backAddress)
open PickScan (Fraction)
open LevelReuse (Cache)

variable {p n a d i : ℕ} {A : Spec.Basis p n} {v : ℚ}
  {seed : Fraction} {mem : Memory} {C : Cache n}

/-- Both directions are pinned down by the output contract, without an
extra hypothesis on the Gram lengths or a reduction hypothesis. -/
theorem readback (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v) :
    readPlan n mem = plan (gsLengthSq A) v n ∧
    readBackwards n mem = (plan (gsLengthSq A) v n).reverse :=
  out.readback (Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos) val

theorem edge_get (back : List (Frame n)) (i : ℕ) (hi : i+1 < back.length) :
    (edges back)[i]? = some (back[i+1], back[i]) := by
  induction i generalizing back with
  | zero =>
    match back with
    | _ :: _ :: _ => rfl
    | [] | [_] => simp at hi
  | succ i ih =>
    match back with
    | _ :: _ :: rest =>
      rw [edges_cons, List.getElem?_cons_succ]
      exact ih _ (Nat.lt_of_succ_lt_succ hi)
    | [] | [_] => simp at hi

/-- Physical backward position zero is the highest record. -/
def backFrame (n : ℕ) (mem : ℕ → ℤ) (i : ℕ) : Frame n :=
  readFrame n mem (backAddress mem i)

theorem physical_edge (mem : ℕ → ℤ) (n : ℕ) (hi : i+1 < (mem 218).toNat) :
    (edges (readBackwards n mem))[i]? = some (backFrame n mem (i+1), backFrame n mem i) := by
  have len : i+1 < (readBackwards n mem).length := by simpa only [readBackwards,
    List.length_ofFn] using hi
  rw [edge_get _ _ len]
  simp only [readBackwards, List.getElem_ofFn, backFrame]

structure Fields (mem : ℕ → ℤ) (r : ℕ) (f : Frame n) : Prop where
  start : mem r = (f.start : ℤ)
  variance : (mem (r+1) : ℚ) / mem (r+2) = f.variance
  index : mem (r+3) = (f.result.index : ℤ)
  cut : mem (r+4) = (f.cut : ℤ)
  flag : mem (r+5) = if f.result.variance.isSome then 0 else 1

theorem fields_at (out : Output a d (gsLengthSq A) v C seed mem)
    (val : (seed.num : ℚ) / seed.den = v) (hi : i < (plan (gsLengthSq A) v n).length) :
    Fields mem (SpineRAM.top d i) (plan (gsLengthSq A) v n)[i] := by
  have row := SpineRAM.row_fields (out.rows i hi)
  refine ⟨row.1, ?_, row.2.2.2.1, row.2.2.2.2.1, row.2.2.2.2.2⟩
  rw [row.2.1, row.2.2.1, SpineRAM.actual]
  split
  · rename_i eq
    subst i
    have hd : (plan (gsLengthSq A) v n)[0] = Spine.call (gsLengthSq A) 0 v n := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hi, ← List.head?_eq_getElem?, Spine.head_plan]
    rw [hd]
    exact val
  · exact NextNorm.fraction_value _

theorem backward_at (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v)
    (hi : i < (mem 218).toNat) :
    let fs := plan (gsLengthSq A) v n
    let j := fs.length - 1 - i
    ∃ hj : j < fs.length, backFrame n mem i = fs[j] ∧
      Fields mem (backAddress mem i) (backFrame n mem i) ∧
      Context (gsLengthSq A) n (backFrame n mem i) := by
  intro fs j
  rw [out.count, Int.toNat_natCast] at hi
  have hj : j < fs.length := by unfold j fs; omega
  have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos
  have eq : backFrame n mem i = fs[j] := by
    rw [backFrame, out.back i hi]
    exact out.at_index tr val j hj
  refine ⟨hj, eq, ?_, ?_⟩
  · rw [eq, out.back i hi]
    exact fields_at out val hj
  · rw [eq]
    exact tr.context _ (List.getElem_mem hj)

/-- At each edge both descriptors are genuine calls. The earlier one
ends immediately before the later record in memory, regardless of cuts. -/
theorem adjacent (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v)
    (hi : i+1 < (mem 218).toNat) :
    let f := backFrame n mem (i+1)
    let g := backFrame n mem i
    backAddress mem (i+1) + 6 = backAddress mem i ∧
      Fields mem (backAddress mem (i+1)) f ∧ Fields mem (backAddress mem i) g ∧
      Context (gsLengthSq A) n f ∧ Context (gsLengthSq A) n g ∧ Follows f g := by
  intro f g
  have lo : i < (mem 218).toNat := by omega
  obtain ⟨hf, ef, ff, cf⟩ := backward_at out pos val hi
  obtain ⟨hg, eg, fg, cg⟩ := backward_at out pos val lo
  rw [out.count, Int.toNat_natCast] at hi lo
  let fs := plan (gsLengthSq A) v n
  have eq : fs.length - 1 - i = fs.length - 1 - (i+1) + 1 := by unfold fs; omega
  refine ⟨?_, ff, fg, cf, cg, ?_⟩
  · rw [out.back _ hi, out.back _ lo, ← SpineRAM.top_succ]
    exact congrArg (SpineRAM.top d) eq.symm
  · have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos
    unfold f g
    rw [ef, eg]
    have hi' : fs.length - 1 - (i+1) + 1 < fs.length := by rw [← eq]; exact hg
    have he := tr.chain.getElem _ hi'
    have cast (j : ℕ) (hj : j < fs.length) (ej : j = fs.length - 1 - (i+1) + 1) :
        Follows fs[fs.length - 1 - (i+1)] fs[j] := by
      subst j
      exact he
    exact cast _ hg eq

/-- An emission expressed directly using the two signed quotients, the
earlier index and the original data at the current offset. -/
theorem address_kernel {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (out : Output a d (gsLengthSq A) v C seed mem) (pos : 0 < v)
    (val : (seed.num : ℚ) / seed.den = v) (hi : i+1 < (mem 218).toNat)
    (t : Fin p → ℚ) (b : ℕ) :
    let r := backAddress mem (i+1)
    let s := backAddress mem i
    kernel bits A t b (backFrame n mem (i+1)) (backFrame n mem i) =
      invoke bits n b ((mem (s+1) : ℚ) / mem (s+2))
        (Pick.qSq ((mem (r+1) : ℚ) / mem (r+2)) n (mem (r+3)).toNat)
        ((⟨n, A, t⟩ : Problem p).cut (mem s).toNat) := by
  intro r s
  obtain ⟨_, ff, fg, _, cg, _⟩ := adjacent out pos val hi
  unfold r s
  rw [kernel_eq bits cg, fg.variance, ff.variance, ff.index, fg.start, Int.toNat_natCast,
    Int.toNat_natCast]
  rfl

/-- The number of emissions is exactly one less than the physical count. -/
theorem emissions (out : Output a d (gsLengthSq A) v C seed mem) :
    (edges (readBackwards n mem)).length + 1 = (mem 218).toNat ∧
      (edges (readBackwards n mem)).length ≤ n := by
  obtain ⟨lo, hi⟩ := Spine.length_plan (gsLengthSq A) v n
  rw [edges_length, readBackwards, List.length_ofFn, out.count, Int.toNat_natCast]
  omega

#print axioms backFrame
#print axioms Fields
#print axioms edge_get
#print axioms readback
#print axioms physical_edge
#print axioms fields_at
#print axioms backward_at
#print axioms adjacent
#print axioms address_kernel
#print axioms emissions

end CVPRelease.SpineLaw
