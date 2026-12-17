import ExactCVP.ReleaseForestBoundStream

/-!
# From clipped trees to actual finite tapes

The sampler premise quantifies over every shear and every seed, including
any seed returning a fallback. The route reader preserves the mark. All
subsequent arguments concern ordered lists and each tree's own live state.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream
open Front (Bits)

variable {d m n N W B : ℕ} {sample : Front.Sampler d m n B}

/-- The sampler contract has no success flag or exception predicate. -/
def SamplerFits (W : ℕ) (sample : Front.Sampler d m n B) : Prop :=
  ∀ M seed, Fits W (sample M seed)

/-- Arbitrary repetitions, shears, group choices, lengths and routes. -/
def HistoryFits (W : ℕ) (h : List (Front.Run d m N n)) : Prop :=
  ∀ r ∈ h, BatchFits W r.2

/-- The mark of each occurrence was drawn with the matrix of its own tree.
There is no distinctness or independence requirement on the seed witnesses. -/
def Sampled (sample : Front.Sampler d m n B) (h : List (Front.Run d m N n)) : Prop :=
  ∀ r ∈ h, ∀ a ∈ r.2, ∃ seed, sample r.1 seed = a.value

theorem Sampled.history {h : List (Front.Run d m N n)} (hh : Sampled sample h)
    (hs : SamplerFits W sample) : HistoryFits W h := by
  intro r hr a ha
  obtain ⟨seed, eq⟩ := hh r hr a ha
  rw [← eq]
  exact hs _ seed

section Reader

theorem readList_source {α : Type*} {b : ℕ} (f : Bits b → α) (r : ℕ)
    (x : Bits (b * r)) : ∀ y ∈ Front.readList f r x, ∃ seed, f seed = y := by
  induction r with
  | zero => exact fun _ hy => False.elim (List.not_mem_nil hy)
  | succ r ih =>
    rw [Front.readList, List.forall_mem_cons]
    exact ⟨⟨_, rfl⟩, ih _⟩

theorem readRecord_source {α : Type*} (p : ℕ) (f : Bits B → α) (k : ℕ)
    (x : Bits (Front.recordBits B p k)) :
    ∃ seed, f seed = (Front.readRecord p f k x).value := by
  induction k with
  | zero => exact ⟨(Front.cut (p + 1) B x).2, rfl⟩
  | succ k ih => exact ih (Front.cut (p + 1) (Front.recordBits B p k) x).2

theorem readTrial_source (k w : ℕ) (sample : Front.Sampler d m n B)
    (x : Bits (Front.treeBits d m n k w B)) :
    let r := Front.readTrial k w sample x
    ∀ a ∈ r.2, ∃ seed, sample r.1 seed = a.value := by
  simp only [Front.readTrial]
  intro a ha
  obtain ⟨t, rfl⟩ := readList_source _ _ _ a ha
  exact readRecord_source _ _ _ t

/-- A deterministic decoding statement on every tape, also when B or R is zero. -/
theorem readHistory_source (k w R : ℕ) (sample : Front.Sampler d m n B)
    (x : Bits (Front.totalBits d m n k w B R)) :
    Sampled sample (Front.readHistory k w R sample x) := by
  intro r hr
  obtain ⟨t, rfl⟩ := readList_source (Front.readTrial k w sample) R x r hr
  exact readTrial_source k w sample t

theorem readHistory (k w R : ℕ) (hs : SamplerFits W sample)
    (x : Bits (Front.totalBits d m n k w B R)) :
    HistoryFits W (Front.readHistory k w R sample x) :=
  (readHistory_source k w R sample x).history hs

end Reader

variable (split : Front.Split d m n) (order : Front.Order d m n) (a₀ w : ℕ)

/-- The input cutoff is `arrivals`, and the separate root cutoff is `cap`. -/
theorem runTree_eq_capped (r : Front.Run d m N n) :
    Front.runTree split order a₀ w r =
      PairStream.capped (IntegerTree.rules (Front.key split order r.1))
        (Front.arrivals n d w) (Front.cap a₀ d w) r.2 := by
  rw [Front.runTree, Front.loop_eq]
  rfl

theorem runTree_invariant {r : Front.Run d m N n} (hr : BatchFits W r.2) :
    LimitedFits W (IntegerTree.rules (Front.key split order r.1))
      (Front.arrivals n d w) (Front.cap a₀ d w) initial r.2 :=
  capped_invariant _ _ _ hr

theorem runTree {r : Front.Run d m N n} (hr : BatchFits W r.2) :
    ∀ z ∈ Front.runTree split order a₀ w r, Fits W z :=
  (runTree_invariant split order a₀ w (r := r) hr).loop

/-- The complete two-budget invariant for each individual member of a history. -/
def ForestFits (W : ℕ) (split : Front.Split d m n) (order : Front.Order d m n)
    (a₀ w : ℕ) (h : List (Front.Run d m N n)) : Prop :=
  ∀ r ∈ h, LimitedFits W (IntegerTree.rules (Front.key split order r.1))
    (Front.arrivals n d w) (Front.cap a₀ d w) initial r.2

variable {h : List (Front.Run d m N n)}

theorem runForest_invariant (hh : HistoryFits W h) : ForestFits W split order a₀ w h :=
  fun r hr => runTree_invariant split order a₀ w (r := r) (hh r hr)

/-- Even in an arbitrary supplied forest the unread suffix of each trial
can be left completely unbounded. -/
theorem runForest_of_consumed
    (hh : ∀ r ∈ h, BatchFits W (r.2.take
      (limited (IntegerTree.rules (Front.key split order r.1))
        (Front.arrivals n d w) (Front.cap a₀ d w) initial r.2).1)) :
    ForestFits W split order a₀ w h :=
  fun r hr => limited_fits _ _ _ live_initial (hh r hr)

theorem ForestFits.roots {split : Front.Split d m n} {order : Front.Order d m n} {a₀ w : ℕ}
    (hf : ForestFits W split order a₀ w h) :
    ∀ z ∈ Front.runForest split order a₀ w h, Fits W z := by
  intro z hz
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp hz
  exact (hf r hr).loop z he

theorem runForest (hh : HistoryFits W h) :
    ∀ z ∈ Front.runForest split order a₀ w h, Fits W z :=
  (runForest_invariant split order a₀ w hh).roots

/-- The full internal bound, specialized to all the trials read by `execute`. -/
theorem execute_invariant (k a₀ w R : ℕ) (hs : SamplerFits W sample)
    (x : Bits (Front.totalBits d m n k w B R)) :
    ForestFits W split order a₀ w (Front.readHistory k w R sample x) :=
  runForest_invariant split order a₀ w (readHistory k w R hs x)

theorem execute (k a₀ w R : ℕ) (hs : SamplerFits W sample)
    (x : Bits (Front.totalBits d m n k w B R)) :
    ∀ z ∈ Front.execute split order k a₀ w R sample x, Fits W z :=
  (execute_invariant split order k a₀ w R hs x).roots

/-- The matrix caller merely supplies the split and column order. -/
theorem matrixRoots_invariant (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (k a₀ w R : ℕ) (hs : SamplerFits W sample) (x : Bits (Front.totalBits d m n k w B R)) :
    ForestFits W (fun z i => z (order.invFun i)) order.toFun a₀ w
      (Front.readHistory k w R sample x) :=
  execute_invariant _ _ _ _ _ _ hs x

theorem matrixRoots (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (k a₀ w R : ℕ) (hs : SamplerFits W sample) (x : Bits (Front.totalBits d m n k w B R)) :
    ∀ z ∈ Front.matrixRoots order k a₀ w R sample x, Fits W z :=
  (matrixRoots_invariant order k a₀ w R hs x).roots

#print axioms SamplerFits
#print axioms HistoryFits
#print axioms Sampled
#print axioms Sampled.history
#print axioms readList_source
#print axioms readRecord_source
#print axioms readTrial_source
#print axioms readHistory_source
#print axioms readHistory
#print axioms runTree_eq_capped
#print axioms runTree_invariant
#print axioms runTree
#print axioms ForestFits
#print axioms runForest_invariant
#print axioms runForest_of_consumed
#print axioms ForestFits.roots
#print axioms runForest
#print axioms execute_invariant
#print axioms execute
#print axioms matrixRoots_invariant
#print axioms matrixRoots

end CVPRelease.ForestBound
