import ExactCVP.ReleaseSpineLawOutput

/-!
# Stopping the reader at an arbitrary backward position

After the first read there is just the terminal table. After i+1 reads
the live table has the exact recursive law at backward position i. The
next read supplies the earlier descriptor needed for one emission.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame)
open RecPlan (fair)

open LinftySVP.Algorithm (Memory)
open SpineRAM (Output readBackwards)
open GDD.Prob (iidList)

variable {p n i a d b : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
  {back : List (Frame n)} {mem : Memory} {seed : PickScan.Fraction} {C : LevelReuse.Cache n}
  {S : Type}

theorem split_at (hi : i < back.length) :
    back.reverse = (back.drop (i+1)).reverse ++ back[i] :: (back.take i).reverse := by
  have h := congrArg List.reverse (List.take_append_drop (i+1) back)
  rw [List.reverse_append, List.take_succ_eq_append_getElem hi, List.reverse_append,
    List.reverse_singleton, List.singleton_append] at h
  exact h.symm

/-- Reading a nonempty prefix is a marginal of the complete history. -/
theorem prefix_joint (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (hi : i < back.length) :
    (joint fair A t b back).map (List.drop (back.length - (i+1))) =
      joint fair A t b (back.take (i+1)) := by
  have h := joint_drop A t b (back.drop (i+1)).reverse back[i] (back.take i).reverse
  rw [← split_at hi, List.reverse_reverse, List.length_reverse, List.length_drop] at h
  rw [h, List.reverse_cons, List.reverse_reverse, List.take_succ_eq_append_getElem hi]

theorem Agreement.prefix_typed (h : Agreement A t v b back) (hi : i < back.length) :
    let f := back[i]
    let B := Projector.image A f.start
    let y := projectOff A f.start t
    let l := f.cols - (Projector.step B f.variance n).cut.val
    (finalTable fair A t b (back.take (i+1))).map (read l) =
      RecPlan.build fair n b B y f.variance := by
  intro f B y l
  have law := h.table (split_at hi)
  rw [List.length_reverse, List.length_drop] at law
  rw [← top_joint, ← prefix_joint A t b hi, PMF.map_comp, PMF.map_comp]
  exact law

/-- One physical read followed by one state transition. -/
theorem sweep_take {M : Type → Type} [Monad M] (next : Step M n S)
    (init : M S) (hi : i+1 < back.length) :
    sweep next init (back.take (i+2)) =
      (sweep next init (back.take (i+1)) >>= next back[i+1] back[i]) := by
  rw [List.take_succ_eq_append_getElem hi,
    List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt hi), List.append_assoc,
    List.singleton_append, sweep, edges_snoc, List.foldl_append]
  rfl

/-- The current live table, with the rank from its own record, for every
in-bounds partial read of the output memory. -/
theorem output_prefix (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v) (t : Fin p → ℚ) (b : ℕ)
    (hi : i < (mem 218).toNat) :
    let f := backFrame n mem i
    let B := Projector.image A f.start
    let y := projectOff A f.start t
    let l := f.cols - (Projector.step B f.variance n).cut.val
    (finalTable fair A t b ((readBackwards n mem).take (i+1))).map (read l) =
      RecPlan.build fair n b B y f.variance := by
  have len : i < (readBackwards n mem).length := by
    simpa only [readBackwards, List.length_ofFn] using hi
  have law := (output out pos val t b).prefix_typed len
  have frame : (readBackwards n mem)[i] = backFrame n mem i := by
    simp only [readBackwards, List.getElem_ofFn, backFrame]
  rw [frame] at law
  exact law

/-- The precise conditional forest at a given physical position. The
child law runs once. The entire deeper history remains in the outcome. -/
theorem prefix_forest (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (m : ℕ → ℤ)
    (hi : i+1 < (m 218).toNat) :
    let readTo := fun k => joint fair A t b ((readBackwards n m).take k)
    let f := backFrame n m (i+1)
    let g := backFrame n m i
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := depth n g.result.index
    let w := Regime.pad n
    readTo (i+2) = (readTo (i+1)).bind fun h =>
      let r := marks B y g.variance n g.result (top h)
      (iidList (ProjectForest.one j w r.sample) (Cover.repetitions g.cols w b)).map
        (fun trees => erase (TableRows.select (TableRows.score B y)
          (TableRows.margin n (goalSq f)) trees.flatten) :: h) := by
  intro readTo f g B y j w
  have len : i+1 < (readBackwards n m).length := by
    simpa only [readBackwards, List.length_ofFn] using hi
  have eq : readTo (i+2) = (readTo (i+1)).bind (extend (kernel fair A t b f g)) := by
    unfold readTo joint
    rw [sweep_take _ _ len]
    simp only [readBackwards, List.getElem_ofFn, f, g, backFrame]
    rfl
  rw [eq]
  apply congrArg (PMF.bind _)
  funext h
  rw [extend, kernel, PMF.monad_map_eq_map, PMF.monad_map_eq_map, recorded_forest]
  erw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Convert a chronological decomposition back to a cursor position. -/
theorem back_at {pre post : List (Frame n)} {f : Frame n}
    (split : back.reverse = pre ++ f :: post) :
    ∃ hi : post.length < back.length, back[post.length] = f ∧
      back.take (post.length+1) = (f :: post).reverse := by
  have eq : back = post.reverse ++ f :: pre.reverse := by
    rw [← List.reverse_reverse back, split, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  have hi : post.length < back.length := by
    rw [eq, List.length_append, List.length_reverse, List.length_cons]
    omega
  have atPos : back[post.length] = f := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, eq, List.getElem?_append_right (by simp),
      List.length_reverse, Nat.sub_self]
    rfl
  refine ⟨hi, atPos, ?_⟩
  rw [List.take_succ_eq_append_getElem hi, atPos, List.reverse_cons, eq]
  have left := List.take_left (l₁ := post.reverse) (l₂ := f :: pre.reverse)
  rw [List.length_reverse] at left
  rw [left]

/-- A position-by-position sufficient condition for stateful refinement.
The premise concerns only the states reached after the actual number
of reads, with the old live table of the correct rank. -/
theorem matches_at {view : S → Table} {next : Step PMF n S} {init : PMF S}
    (step : ∀ i (hi : i+1 < back.length),
      ∀ s ∈ (sweep next init (back.take (i+1))).support, Width back[i].remaining (view s) →
        (next back[i+1] back[i] s).map view = kernel fair A t b back[i+1] back[i] (view s)) :
    Matches A t b back.reverse view next init := by
  intro pre f g gs split _ _ _
  obtain ⟨hf, ef, _⟩ := back_at split
  have split' : back.reverse = (pre ++ [f]) ++ g :: gs := by
    rw [List.append_assoc, List.singleton_append, split]
  obtain ⟨_, eg, take⟩ := back_at split'
  have law := step gs.length hf
  change back[gs.length+1]'hf = f at ef
  rw [take, ef, eg] at law
  exact law

/-- The reader can check a single physical position without building a
log in memory. The returned joint law follows by observation alone. -/
theorem stateful_output {view : S → Table} {next : Step PMF n S} {init : PMF S}
    (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v)
    (start : init.map view = PMF.pure terminal)
    (step : ∀ i, i+1 < (mem 218).toNat →
      let f := backFrame n mem (i+1)
      let g := backFrame n mem i
      ∀ s ∈ (sweep next init ((readBackwards n mem).take (i+1))).support,
        Width g.remaining (view s) →
        (next f g s).map view = kernel fair A t b f g (view s)) :
    (logged view next init (readBackwards n mem)).map (observe view) =
      (archive fair n b (n+1) A t v).map store ∧
    (sweep next init (readBackwards n mem)).map (read (rank A v) ∘ view) =
      RecPlan.build fair n b A t v := by
  apply (output out pos val t b).stateful start
  apply matches_at
  intro i hi
  simp only [readBackwards, List.length_ofFn] at hi
  simp only [readBackwards, List.getElem_ofFn]
  exact step i hi

#print axioms back_at
#print axioms matches_at
#print axioms stateful_output
#print axioms split_at
#print axioms prefix_joint
#print axioms Agreement.prefix_typed
#print axioms sweep_take
#print axioms output_prefix
#print axioms prefix_forest

end CVPRelease.SpineLaw
