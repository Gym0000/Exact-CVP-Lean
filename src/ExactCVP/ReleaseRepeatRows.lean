import ExactCVP.ReleaseDenseCoeff
import ExactCVP.ReleaseChunks
import ExactCVP.ReleaseSignedPrice

/-!
# Cost of materializing the third table separately at every occupied key

One list scan suffices per nonempty rectangle. Such scans need to occur
only after the tile gate opens. The first pass uses just the length of the
third list. No injectivity condition on a row or an event is needed.
-/
namespace CVPRelease.RepeatRows
open Spec (Basis Coeff)
open Twice TileRows CVP.Parameters CVP.BlockSearch
variable {m n T : ℕ} {raw : List (Pair n)} {d : Coeff n}

theorem fibers (xs : List (Pair n)) (keys : Finset (Coeff n))
    (cover : ∀ v ∈ xs, key v ∈ keys) :
    (∑ d ∈ keys, (selectPairs xs d).length) = xs.length := by
  induction xs with
  | nil => simp [selectPairs]
  | cons v xs ih =>
    have here := cover v List.mem_cons_self
    have step (d : Coeff n) :
        (selectPairs (v::xs) d).length =
          (selectPairs xs d).length + if key v = d then 1 else 0 := by
      simp only [selectPairs, List.filter_cons,List.all_eq_true,List.mem_finRange,forall_const,
        decide_eq_true_eq,← funext_iff,key]
      split <;> simp_all
    rw [Finset.sum_congr rfl (fun d _ => step d),Finset.sum_add_distrib,
      ih (fun z hz => cover z (List.mem_cons_of_mem _ hz))]
    simp [here]

theorem partition (xs : List (Pair n)) :
    ((chosen xs).map (fun d => (selectPairs xs d).length)).sum = xs.length := by
  rw [← List.sum_toFinset _ (chosen_nodup xs)]
  exact fibers xs _ (fun z hz => List.mem_toFinset.mpr (mem_chosen.mpr ⟨z.1,z.2,hz,rfl⟩))

theorem occupied (h : d ∈ chosen raw) : (selectPairs raw d) ≠ [] := by
  obtain ⟨x,y,m,e⟩ := mem_chosen.mp h
  exact List.ne_nil_of_mem (mem_selectPairs.mpr ⟨m,e⟩ : (x,y) ∈ selectPairs raw d)

theorem keep_pos (f : Pair n → Fin m → ℤ) (h : raw ≠ []) : 0 < (keepRows f raw).length := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil raw h
  have e : f v ∈ (keepRows f raw).map f := by
    rw [map_keepRows,List.mem_dedup]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨_,hit,_⟩ := List.mem_map.mp e
  exact List.length_pos_of_mem hit

theorem blocks_cover (pos : 0 < T) (v : ℕ) : v ≤ T*blocks v T := by
  by_cases hv : v = 0
  · exact hv ▸ Nat.zero_le _
  rw [Chunks.blocks_eq_succ (Nat.pos_of_ne_zero hv) pos, Nat.mul_comm,Nat.succ_mul]
  have := Nat.lt_div_mul_add (a := v-1) pos
  omega

theorem one (pos : 0 < T) (C : Cleared m n) (h : Coeff n) (v : ℕ) (hd : d ∈ chosen raw) :
    v ≤ T * rectangleCount C h v T (selectPairs raw d) := by
  have first := (Chunks.block_count_bounds (keep_pos (C.midRow h) (occupied hd)) pos).1
  have second := (Chunks.block_count_bounds (keep_pos C.diffRow (occupied hd)) pos).1
  exact (blocks_cover pos v).trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos first second)))

theorem all (pos : 0 < T) (C : Cleared m n) (h : Coeff n) (v : ℕ) (raw : List (Pair n)) :
    v*(chosen raw).length ≤ T * tasks C h v T raw := by
  rw [tasks, ← List.sum_eq_foldr]
  have each (ds : List (Coeff n)) (sub : ds ⊆ chosen raw) :
      v*ds.length ≤ T*(ds.map fun d => rectangleCount C h v T (selectPairs raw d)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.add_comm]
      exact Nat.add_le_add (one pos C h v (sub List.mem_cons_self))
        (ih (List.subset_of_cons_subset sub))
  exact each _ (List.Subset.refl _)

theorem dense (c : CVP.Parameters.Schedule) (B : Basis m n) (t x y : Fin m → ℚ)
    (h : Coeff n) (xs ys : List (Coeff n)) {k : ℕ} (φ : CVP.Recombination.Draw k n) :
    let ps := hashPairs φ xs
    xs.length + ys.length +
      ((chosen ps).map (fun d => (selectPairs ps d).length)).sum + ys.length*(chosen ps).length ≤
        DenseCoeff.charge c B t x y h xs ys φ := by
  intro ps
  rw [partition]
  refine Nat.add_le_add le_rfl ((all (Nat.two_pow_pos (block n)) (prepare B t x y) h ys.length ps).trans ?_)
  have tile : 2^block n ≤ Meter.tile c n :=
    (Nat.le_self_pow (by decide) _).trans (SignedRAM.side_square c n)
  exact Nat.mul_le_mul_right _ tile

end CVPRelease.RepeatRows
