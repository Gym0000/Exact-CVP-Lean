import ExactCVP.ReleaseSlotsSort

/-! Boundary cases for the actual scan. No positivity assumption on the
row count or the first key is needed in the general theorems. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out c : ℕ} {f : Fin u → ℕ}
variable {m : Memory} {ys : List (Fin u)}

theorem empty_exact {f : Fin 0 → ℕ} (lay : Layout w src dst out f)
    (input : Groups.Input m src dst out f []) :
    Exact w scan m 8 startup (Result src dst out f []) := by
  have perm : ([] : List (Fin 0)).Perm (List.finRange 0) := by simp
  exact scan_exact lay ⟨perm, .nil⟩ input

theorem empty_run {f : Fin 0 → ℕ} (lay : Layout w src dst out f)
    (input : Groups.Input m src dst out f []) :
    Runs w scan m 8 startup (Result src dst out f []) :=
  (empty_exact lay input).runs

theorem constant_home (same : ∀ i, f i = c) : home f = fun _ => 0 := by
  funext i
  simp [home, below, same]

theorem constant_multiplicity (same : ∀ i, f i = c) : multiplicity f c = u := by
  simp [multiplicity, Pilot.B.ids, same]

/-- Every output word is zero even if every key is zero or is the largest
representable key. This also covers a singleton whose ID is zero. -/
theorem all_equal_run (lay : Layout w src dst out f) (perm : ys.Perm (List.finRange u))
    (same : ∀ i, f i = c) (input : Groups.Input m src dst out f ys) :
    Runs w scan m (17*u+8) (writes out u) (fun v =>
      Result src dst out f ys v ∧ KeysAt (u := u) v out (fun _ => 0) ∧ multiplicity f c = u) := by
  have ordered : ys.Pairwise (fun i j => f i ≤ f j) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    rw [same, same]
  refine (scan_run lay perm ordered input).result ?_
  intro v _ r
  exact ⟨r, constant_home same ▸ r.stored, constant_multiplicity same⟩

theorem singleton_ids (inj : Function.Injective f) (i : Fin u) :
    Pilot.B.ids f (f i) = [i] := by
  have nd : (Pilot.B.ids f (f i)).Nodup := (List.nodup_finRange u).filter _
  have mem : i ∈ Pilot.B.ids f (f i) := by simp [Pilot.B.ids]
  by_contra ne
  rcases (nd.ne_singleton_iff i).mp ne with empty | ⟨j, hj, diff⟩
  · exact List.ne_nil_of_mem mem empty
  · exact diff (inj (beq_iff_eq.mp (List.mem_filter.mp hj).2))

theorem distinct_multiplicity (inj : Function.Injective f) (i : Fin u) :
    multiplicity f (f i) = 1 := by
  rw [multiplicity, singleton_ids inj]
  rfl

theorem Ordered.distinct_offset (ord : Ordered f ys) (inj : Function.Injective f)
    (k : ℕ) (hk : k < ys.length) : home f ys[k] = k := by
  have hit := ord.contains hk
  rw [mem_rg, distinct_multiplicity inj] at hit
  omega

theorem Ordered.distinct_bijective (ord : Ordered f ys) (inj : Function.Injective f) :
    Function.Bijective (index f) := by
  constructor
  · intro i j eq
    exact inj ((home_eq_iff f i j).mp (congrArg Fin.val eq))
  · intro k
    have hk := k.isLt.trans_eq ord.length.symm
    exact ⟨ys[k.val], Fin.ext (ord.distinct_offset inj _ hk)⟩

/-- With all distinct keys the physical table is exactly the inverse
permutation, with every offset in `Fin u` used once. -/
theorem distinct_run (lay : Layout w src dst out f) (ord : Ordered f ys)
    (inj : Function.Injective f) (input : Groups.Input m src dst out f ys) :
    Runs w scan m (17*u+8) (writes out u) (fun v => Result src dst out f ys v ∧
      Function.Bijective (index f) ∧ (∀ i, multiplicity f (f i) = 1) ∧
      ∀ k (hk : k < ys.length), v (out+ys[k].val) = (k : ℤ)) := by
  refine (scan_run lay ord.perm ord.sorted input).result ?_
  intro v _ r
  refine ⟨r, ord.distinct_bijective inj, distinct_multiplicity inj, ?_⟩
  intro k hk
  rw [r.stored, ord.distinct_offset inj k hk]

end CVPRelease.Slots
