import ExactCVP.ReleaseRootDigitsRoutes

/-!
# Encoding an attaining execution

When one complete binary tree exactly fills the arrivals, any mark produced
by any single seed and matrix can itself occur as the unique output.
The proof constructs a preimage under the actual bit decoder, so the result
also holds for zero-bit payloads and for shears of arbitrary shape.
-/

namespace CVPRelease.RootDigits.Witness

open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber
open Front (Bits)
open Spec (Basis Coeff)

variable {d r l m n B a j w p R : ℕ}

/-- Encode a list using the exact consecutive blocks of the decoder. -/
theorem list_preimage {α : Type} (f : Bits B → α) (xs : List α) (len : xs.length = R)
    (h : ∀ x ∈ xs, ∃ seed, f seed = x) : ∃ b, Front.readList f R b = xs := by
  subst R
  induction xs with
  | nil => exact ⟨fun _ => false, rfl⟩
  | cons x xs ih =>
    obtain ⟨head, eq⟩ := h x List.mem_cons_self
    obtain ⟨tail, rest⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨tape, cut⟩ := (Front.cut_bijective B (B*xs.length)).surjective (head,tail)
    refine ⟨tape, ?_⟩
    change f (Front.cut B (B*xs.length) tape).1 ::
      Front.readList f xs.length (Front.cut B (B*xs.length) tape).2 = x :: xs
    simp only [cut, eq, rest]

/-- Attach digits from the inside out while keeping the same mark seed. -/
theorem record_preimage {α : Type} (p : ℕ) (f : Bits B → α) (seed : Bits B)
    (root : Digit (Nat.pow 2 p)) (ds : List (Digit (Nat.pow 2 p))) (len : ds.length = j) :
    ∃ b, Front.readRecord p f j b = ⟨root,ds,f seed⟩ := by
  subst j
  induction ds using List.reverseRecOn generalizing root with
  | nil =>
    obtain ⟨x, hx⟩ := (Front.digit_bijective p).surjective root
    obtain ⟨b, hb⟩ := (Front.cut_bijective (p+1) B).surjective (x,seed)
    refine ⟨b, ?_⟩
    change Poisson.baseRecord (Front.readDigit p (Front.cut (p+1) B b).1,
      f (Front.cut (p+1) B b).2) = _
    simp only [hb, hx, Poisson.baseRecord]
  | append_singleton ds digit ih =>
    obtain ⟨y, hy⟩ := ih digit
    obtain ⟨x, hx⟩ := (Front.digit_bijective p).surjective root
    obtain ⟨b, hb⟩ := (Front.cut_bijective (p+1) (Front.recordBits B p ds.length)).surjective (x,y)
    rw [List.length_append, List.length_singleton]
    refine ⟨b, ?_⟩
    change Poisson.attach (Front.readDigit p (Front.cut (p+1) (Front.recordBits B p ds.length) b).1,
      Front.readRecord p f ds.length (Front.cut (p+1) (Front.recordBits B p ds.length) b).2) = _
    simp only [hb, hx, hy, Poisson.attach]

/-- Supply a matrix, every payload and all routing digits in a single
trial, with the actual matrix block outside the record loop. -/
theorem trial_preimage (sample : Front.Sampler d r l B) (M : Maps (15*d) r) (seed : Bits B)
    (xs : List (Route (Front.groups j))) (len : xs.length = Front.arrivals l d w)
    (depth : ∀ x ∈ xs, x.2.length = j) :
    ∃ b, Front.readTrial j w sample b = (M, records (sample M seed) xs) := by
  let p := Front.groupBits j
  let f := Front.readRecord p (sample M) j
  let ys := records (sample M seed) xs
  have size : ys.length = Front.arrivals l d w := by
    simpa only [ys, records, List.length_map] using len
  have hs : ∀ x ∈ ys, ∃ b, f b = x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact record_preimage p (sample M) seed u.1 u.2 (depth u hu)
  obtain ⟨y, hy⟩ := list_preimage f ys size hs
  obtain ⟨x, hx⟩ := (Front.readMatrix_bijective (15*d) r).surjective M
  obtain ⟨b, hb⟩ := (Front.cut_bijective (15*d*r)
    (Front.recordBits B p j * Front.arrivals l d w)).surjective (x,y)
  refine ⟨b, ?_⟩
  unfold Front.readTrial
  rw [hb]
  simp only [hx]
  exact congrArg (Prod.mk M) hy

/-- The input cutoff takes the whole list. The single output fits
even at cap one. -/
theorem singleton_tape (order : Fin l ≃ Fin (15*d) ⊕ Fin r)
    (sample : Front.Sampler d r l B) (M : Maps (15*d) r) (seed : Bits B)
    (balance : l-d+4*w = j+1) (a : ℕ) :
    ∃ b, Front.matrixRoots order j a w 1 sample b = [sample M seed] := by
  let z := sample M seed
  let split : Front.Split d r l := fun y i => y (order.invFun i)
  let key := Front.key split order.toFun M
  obtain ⟨xs, _, len, depth, out⟩ := routed (0 : Fin (Front.groups j)) z key j
  have exactLen : xs.length = Front.arrivals l d w := by
    rw [Front.arrivals, Nat.pow_eq, balance, len]
  obtain ⟨trial, ht⟩ := trial_preimage sample M seed xs exactLen depth
  obtain ⟨b, hb⟩ := list_preimage (Front.readTrial j w sample) [(M,records z xs)]
    (R := 1) rfl (fun y hy => ⟨trial, ht.trans (List.mem_singleton.mp hy).symm⟩)
  have run : Front.runTree split order.toFun a w (M,records z xs) = [z] := by
    change Front.loop (IntegerTree.rules key) (Front.arrivals l d w) (Front.cap a d w)
      initial (records z xs) = [z]
    have hs : (records z xs).length ≤ Front.arrivals l d w := by
      rw [records, List.length_map, exactLen]
    rw [Front.loop_eq, ← capped, capped_exact, List.take_of_length_le hs, out]
    exact List.take_of_length_le (Nat.pow_pos (by decide : 0 < 2))

  refine ⟨b, ?_⟩
  change Front.runForest split order.toFun a w (Front.readList (Front.readTrial j w sample) 1 b) = _
  rw [hb, Front.runForest, List.flatMap_cons, run]
  rfl

/-- Support in the actual conditional forest at one repetition. -/
theorem attained {A : Basis m (15*d+r)} {t : Fin m → ℚ} {Q : ℚ} {xs : Child A Q n}
    (M : Maps (15*d) r) (seed : Bits (sampler A t Q n xs).count)
    (balance : 15*d+r-d+4*CVP.Parameters.padding n = Forest.depth A Q n+1) (a : ℕ) :
    [(sampler A t Q n xs).read M seed] ∈
      (Forest.forest A t Q RecPlan.fair n a 1 xs).support :=
  support_iff.mpr (singleton_tape (Shear.order d r) _ M seed balance a)

#print axioms list_preimage
#print axioms record_preimage
#print axioms trial_preimage
#print axioms singleton_tape
#print axioms attained

end CVPRelease.RootDigits.Witness
