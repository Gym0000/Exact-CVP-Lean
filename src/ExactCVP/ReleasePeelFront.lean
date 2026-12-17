import ExactCVP.ReleasePeel

/-!
# Refining the flat-tape forest by packed chronological passes

Here the pass results are mathematical observations of the indexed RAM
loops. The reference program remains Front.execute. In particular this
file does not price a functional evaluation of Slots.home.
-/
namespace CVPRelease.Peel
open CVP CVP.BinaryFiber CVP.PairStream CVP.IntegerAveraging
open RouteLayer (Item)
open Front (Bits Sampler Run arrivals cap readList readRecord readTrial readHistory)
variable {n d m N b p : ℕ} {α : Type}

theorem depth (f : Bits b → α) (k : ℕ) (x : Bits (Front.recordBits b p k)) :
    (readRecord p f k x).inner.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readRecord, Poisson.attach]
    simp only [List.length_append,List.length_singleton,ih]

theorem trial (k w : ℕ) (f : Sampler d m n b)
    (x : Bits (Front.treeBits d m n k w b)) :
    let ys := (readTrial k w f x).2
    ys.length = arrivals n d w ∧ ∀ y ∈ ys, y.inner.length = k := by
  intro ys
  refine ⟨Front.readList_length .., ?_⟩
  intro y mem
  unfold ys readTrial at mem
  obtain ⟨seed,rfl⟩ := ForestBound.readList_source _ _ _ y mem
  exact depth _ _ seed

theorem rules (M : Maps (15*d) m) :
    RouteKey.rowRules M (Shear.order d m) =
      CircleTree.rules (Shear.e d m) M (AddEquiv.refl (Vec (15*d+m))) (Shear.order d m) := by
  let e := Shear.e d m
  let b := AddEquiv.refl (Vec (15*d+m))
  let order := Shear.order d m
  have compat : ∀ z i, e z (order i) = b z i := by
    intro z i
    change z (order.symm (order i)) = z i
    rw [Equiv.symm_apply_apply]
  have key : RouteKey.vectorKey M order = (CircleTree.rules e M b order).key :=
    funext fun j => funext (RouteKey.vectorKey_eq_rules e M b order compat j)
  rw [RouteKey.rowRules,key]
  rfl

theorem tree (k a w : ℕ) (r : Run d m N (15*d+m))
    (short : r.2.length ≤ arrivals (15*d+m) d w)
    (dep : ∀ y ∈ r.2, y.inner.length = k) :
    go r.1 (Shear.order d m) N (cap a d w) k (r.2.map RouteLayer.pack) =
      Front.runTree Shear.splitCoeffs Shear.splitIndex a w r := by
  rw [chronological _ _ _ _ _ dep,rules]
  let b := AddEquiv.refl (Vec (15*d+m))
  have h := Front.one_eq_capped (Shear.e d m) b (Shear.order d m) a w r
  rw [capped_exact,List.take_of_length_le short] at h
  have s : (Shear.splitCoeffs : Front.Split d m (15*d+m)) =
      fun z => Shear.e d m (b.symm z) := funext Shear.splitCoeffs_eq
  have o : (Shear.splitIndex : Front.Order d m (15*d+m)) = (Shear.order d m).toFun :=
    funext Shear.splitIndex_eq
  rw [s,o]
  exact h.symm

theorem tape (k a w R : ℕ) (f : Sampler d m (15*d+m) b)
    (x : Bits (Front.totalBits d m (15*d+m) k w b R)) :
    (readHistory k w R f x).flatMap
      (fun r => go r.1 (Shear.order d m) (Front.groups k) (cap a d w) k
        (r.2.map RouteLayer.pack)) =
      Front.execute Shear.splitCoeffs Shear.splitIndex k a w R f x := by
  unfold Front.execute Front.runForest
  apply List.flatMap_congr
  intro r mem
  obtain ⟨seed,rfl⟩ := ForestBound.readList_source (readTrial k w f) R x _ mem
  obtain ⟨length,dep⟩ := trial k w f seed
  exact tree k a w _ length.le dep

/-- Number of records addressed at every pass, including all records
prepared at the root even when the first burst already fills the cap. -/
def visits (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (N : ℕ) :
    ℕ → List (Row n) → ℕ
  | 0, xs => xs.length
  | j+1, xs => xs.length + visits M order N j (step M order xs.get N (j+1))

theorem visits_bound (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (N k : ℕ) (xs : List (Row n)) : visits M order N k xs ≤ (k+1)*xs.length := by
  induction k generalizing xs with
  | zero => simp [visits]
  | succ k ih =>
    rw [visits,Nat.succ_mul (k+1),Nat.add_comm xs.length]
    exact Nat.add_le_add_right ((ih _).trans
      (Nat.mul_le_mul_left _ (length_step M order xs.get N (k+1)))) _

end CVPRelease.Peel
