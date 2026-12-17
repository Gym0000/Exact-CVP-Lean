import ExactCVP.ReleaseIntegerReverseTimeout

/-!
# The fresh chunk at a random suffix

The suffix before coordinate `i` is unchanged by replacing chunk `i`.
Splitting that chunk off the uniform product therefore works for any
observation of the state and chunk, including the actual timeout flag.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits)

variable {d b w p : ℕ} {q : Fin d → ℚ} {c : Fin d → State d → ℚ}

private theorem pair_law {X Y α β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (F : X → α) (g : α → Y → β) :
    (Draw.uniform (X × Y)).map (fun t => g (F t.1) t.2) =
      ((Draw.uniform (X × Y)).map (fun t => F t.1)).bind
        fun v => (Draw.uniform Y).map (g v) := by
  have he : (Draw.uniform (X × Y)).map (fun t => F t.1) = (Draw.uniform X).map F := by
    rw [Scalar.uniform_pair, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind (Draw.uniform X)) (funext fun a => PMF.map_const (Draw.uniform Y) (F a))
  rw [he, PMF.bind_map, Scalar.uniform_pair, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

/-- Observing an arbitrary function of all the other chunks leaves the
selected chunk uniform. The final observation can depend on both. -/
private theorem split_law {α β : Type} (i : Fin d) (F : (Fin d → Tape b) → α)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y) (g : α → Tape b → β) :
    (Draw.uniform (Fin d → Tape b)).map (fun x => g (F x) (x i)) =
      ((Draw.uniform (Fin d → Tape b)).map F).bind
        fun v => (Draw.uniform (Tape b)).map (g v) := by
  let R := {j // j ≠ i} → Tape b
  let e : (Fin d → Tape b) ≃ R × Tape b :=
    (Equiv.funSplitAt i (Tape b)).trans (Equiv.prodComm _ _)
  let H : R → α := fun r => F (e.symm (r, fun _ => false))
  have he (x : Fin d → Tape b) : F x = H (e x).1 := by
    apply hf
    intro j hj
    have ht := congrFun (congrArg Prod.fst (e.apply_symm_apply ((e x).1, fun _ => false)))
      (⟨j, hj⟩ : {j // j ≠ i})
    exact ht.symm
  have h := pair_law H g
  rw [← Draw.uniform_map_equiv e, PMF.map_comp, PMF.map_comp] at h
  conv_lhs => arg 1; ext x; rw [he]
  conv_rhs => arg 1; arg 1; ext x; rw [he]
  exact h

/-- Even a center that reads the whole state has no access to its own chunk
through that state. Only the strictly later chunks can affect it. -/
theorem before_loop_congr (f : Fin d → State d → Tape b → ℤ) (i : Fin d)
    (x y : Fin d → Tape b) (he : ∀ j, i < j → x j = y j) :
    before i (Reverse.loop d f x) = before i (Reverse.loop d f y) := by
  apply before_congr
  intro j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    intro hj
    have e := before_congr (fun l hl => ih l hl (hj.trans hl))
    rw [Reverse.loop_apply f x j, Reverse.loop_apply f y j, e, he j hj]

/-- Joint law of any scalar observation with the suffix already sampled.
Only the current chunk is integrated against a fresh uniform tape. -/
theorem local_law {α : Type} (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (i : Fin d) (g : State d → Tape (tapeBound w p) → α) :
    (Draw.uniform (Tape (tapeBits d w p))).map
        (fun x => g (before i (program w p q c x)) (Scalar.chunk x i)) =
      ((reversePMF 0 d (kernel p q c)).map (before i)).bind
        fun v => (Draw.uniform (Tape (tapeBound w p))).map (g v) := by
  let f := fun j z => draw (b := tapeBound w p) p (q j) (c j z)
  have h := split_law i (fun x => before i (Reverse.loop d f x))
    (fun x y he => before_loop_congr f i x y (fun j hj => he j (ne_of_gt hj))) g
  rw [← Reverse.chunks_law d (tapeBound w p), PMF.map_comp, PMF.map_comp] at h
  rw [← program_law hq hw hp, PMF.map_comp]
  exact h

/-- Flag at the center reached by this particular execution. -/
def timeoutAt (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (i : Fin d) : Bool :=
  timedOut p (q i) (c i (before i (program w p q c x))) (Scalar.chunk (w := tapeBound w p) x i)

theorem timeoutAt_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (i : Fin d) :
    GDD.Prob.eventProb (Draw.uniform (Tape (tapeBits d w p)))
      {x | timeoutAt w p q c x i = true} ≤ 1 / (2 : ℝ) ^ (p + 1) := by
  let g := fun v => timedOut (b := tapeBound w p) p (q i) (c i v)
  let K := fun v => (Draw.uniform (Tape (tapeBound w p))).map (g v)
  have he := local_law hq hw hp c i g
  change GDD.Prob.eventProb _ ((fun x => g (before i (program w p q c x))
    (Scalar.chunk x i)) ⁻¹' {true}) ≤ _
  rw [← GDD.Prob.eventProb_map, he, GDD.Prob.eventProb_bind]
  refine GDD.Prob.tsum_weighted_le_of_support _ (GDD.Prob.summable_weighted _
    (fun v => GDD.Prob.eventProb_nonneg (K v) {true})
    (fun v => GDD.Prob.eventProb_le_one (K v) {true})) ?_
  intro v _
  rw [GDD.Prob.eventProb_map]
  exact chunk_timeout_le (hq i) (hw i) hp _

/-- Probability that any call exhausted its budget, allowing the centers
at all earlier positions to depend on those fallback values. -/
theorem any_timeout_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    GDD.Prob.eventProb (Draw.uniform (Tape (tapeBits d w p)))
      {x | ∃ i, timeoutAt w p q c x i = true} ≤ (d : ℝ) / 2 ^ (p + 1) := by
  let U := Draw.uniform (Tape (tapeBits d w p))
  let E := fun i => {x | timeoutAt w p q c x i = true}
  have he : {x | ∃ i, timeoutAt w p q c x i = true} = ⋃ i, E i := by ext; simp [E]
  rw [he]
  exact (GDD.Prob.eventProb_iUnion_le U E).trans
    ((Finset.sum_le_sum fun i _ => timeoutAt_le hq hw hp c i).trans_eq (by simp [div_eq_mul_inv]))

#print axioms pair_law
#print axioms split_law
#print axioms before_loop_congr
#print axioms timeoutAt_le

end CVPRelease.IntegerReverse
