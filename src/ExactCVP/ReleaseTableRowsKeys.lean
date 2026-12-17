import ExactCVP.ReleaseTableRowsTape

/-!
# Independence of the auxiliary feature coordinates

At shear rank zero, changing feature coordinates can relabel the middle
keys. It does not change which records meet. We track the slot attached
to each possible input and the entire ordered stream arriving at the root.
This also preserves cuts within a final burst of outputs.
-/

namespace CVPRelease.TableRows

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream

variable {N m B : ℕ}

section Relabel

variable (f g : ℕ → Vec m → Vec m)

/-- Compare the slots at keys that can actually be queried by climbing.
The remaining route determines the depth of the lookup. -/
private def Agree (s t : Middle N (Vec m) (Vec m)) : Prop :=
  ∀ (r : Digit N) (ds : List (Digit N)) (i : Fin N) (x : Vec m),
    s (r, ds, i, f (ds.length+1) x) = t (r, ds, i, g (ds.length+1) x)

variable (same : ∀ (j : ℕ) (x y : Vec m), f (j+1) x = f (j+1) y ↔ g (j+1) x = g (j+1) y)

include same

private theorem update_agree {s t : Middle N (Vec m) (Vec m)} (h : Agree f g s t)
    (r : Digit N) (ds : List (Digit N)) (i : Fin N) (x : Vec m) (a : Slot (Vec m)) :
    Agree f g (Function.update s (r, ds, i, f (ds.length+1) x) a)
      (Function.update t (r, ds, i, g (ds.length+1) x) a) := by
  intro r' ds' i' y
  have he :
      (r', ds', i', f (ds'.length+1) y) = (r, ds, i, f (ds.length+1) x) ↔
      (r', ds', i', g (ds'.length+1) y) = (r, ds, i, g (ds.length+1) x) := by
    by_cases eq : ds' = ds
    · subst ds'
      simp only [Prod.mk.injEq, same]
    · simp [eq]
  simp only [Function.update_apply, he, h r' ds' i' y]

private theorem climb_agree (r : Digit N) (ds : List (Digit N)) (x : Vec m)
    (s t : Middle N (Vec m) (Vec m)) (h : Agree f g s t) :
    let u := climb (IntegerTree.rules f) r ds x s
    let v := climb (IntegerTree.rules g) r ds x t
    Agree f g u.1 v.1 ∧ u.2 = v.2 := by
  induction ds generalizing x s t with
  | nil => exact ⟨h, rfl⟩
  | cons d ds ih =>
    let k := (r, ds, d.1, g (ds.length+1) x)
    let z := middleStep (t k) (onSide d.2 x)
    have upd := update_agree f g same h r ds d.1 x z.1
    simp only [climb, IntegerTree.rules, Nat.succ_ne_zero, ↓reduceIte, keyed, h r ds d.1 x]
    cases hz : (middleStep (t (r, ds, d.1, g (ds.length+1) x)) (onSide d.2 x)).2 with
    | nil => exact ⟨upd, rfl⟩
    | cons a tail => exact ih _ _ _ upd

private theorem rise_eq (xs : Cover.Batch N m) (s t : Middle N (Vec m) (Vec m))
    (h : Agree f g s t) :
    (PairStream.run (rise (IntegerTree.rules f)) s xs).2 =
      (PairStream.run (rise (IntegerTree.rules g)) t xs).2 := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨inv, he⟩ := climb_agree f g same x.rootDigit x.inner x.value s t h
    simp only [PairStream.run, rise, he, ih _ _ inv]

/-- Equality of the inner key tests suffices for equality in emission order,
for any batch and any pair of fuel bounds. The root uses ordinary parity. -/
theorem capped_congr (T C : ℕ) (xs : Cover.Batch N m) :
    capped (IntegerTree.rules f) T C xs = capped (IntegerTree.rules g) T C xs := by
  have he := rise_eq f g same (xs.take T) initial.slots initial.slots (fun _ _ _ _ => rfl)
  simp only [capped_exact, outputs, run_factors, he]
  rfl

end Relabel

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec m) (order : Order m)

/-- In any feature coordinates, the middle equality relation is parity of
the original integer rows. No identification of the key values is needed. -/
theorem key_eq_iff (j : ℕ) (x y : Vec m) :
    CircleKeys.vectorKey e M b order j x = CircleKeys.vectorKey e M b order j y ↔
      digits 2 x = digits 2 y := by
  have h := CircleKeys.vectorKey_eq_iff e M b order j (b.symm x) (b.symm y)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, CircleKeys.level_aux] at h
  rw [h, digits_eq_iff]
  constructor
  · rintro ⟨z, _, hz⟩
    change z + z = b.symm x - b.symm y at hz
    refine ⟨b z, ?_⟩
    simpa only [map_add, map_sub, AddEquiv.apply_symm_apply, two_smul] using
      (congrArg b hz).symm
  · rintro ⟨z, hz⟩
    refine ⟨b.symm z, AddSubgroup.mem_top _, ?_⟩
    change b.symm z + b.symm z = b.symm x - b.symm y
    rw [← map_add, ← map_sub, hz, two_smul]

/-- The feature equivalence can be chosen independently of the coefficient
basis. This identity is for each input batch, even off the routed support. -/
theorem output_parity (w : ℕ) (xs : Cover.Batch N m) :
    Cover.output e M b order w xs =
      capped (IntegerTree.rules (fun _ => digits 2)) (2 ^ (m + 4*w)) (2 ^ (m + 4*w)) xs :=
  capped_congr _ _ (fun j => key_eq_iff e M b order (j+1)) _ _ xs

/-- Transfer the actual ordered observations for an arbitrary feature map. -/
theorem raw_map_any (j w R : ℕ) (sample : Front.Bits B → Vec m) (x : Tape m j w B R) :
    (raw order j w R sample x).map b.symm =
      Cover.collect (Cover.one e M b order w) (batches j w R sample x) := by
  let e₀ : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ) := {
    toFun := fun v i => b v (order.symm i)
    invFun := fun z => b.symm fun i => z (order i)
    left_inv := fun v => by simp
    right_inv := fun z => by funext i; simp
    map_add' := fun v y => by funext i; simp }
  have hs : (fun z => e₀ (b.symm z)) = fun z i => z (order.invFun i) := by
    funext z i
    change b (b.symm z) (order.symm i) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  have ho : Cover.one (N := Front.groups j) e₀ M b order w = Cover.one e M b order w := by
    funext xs
    rw [Cover.one, Cover.one, Cover.points, Cover.points, output_parity, output_parity]
  rw [raw_map e₀ M b order hs, ho]

end Coordinates

#print axioms Agree
#print axioms update_agree
#print axioms climb_agree
#print axioms rise_eq
#print axioms capped_congr
#print axioms key_eq_iff
#print axioms output_parity
#print axioms raw_map_any

end CVPRelease.TableRows
