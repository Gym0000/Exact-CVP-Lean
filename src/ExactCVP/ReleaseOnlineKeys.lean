import ExactCVP.ReleaseOnlineWalk
import ExactCVP.ReleaseTileCount

/-!
# One inspect-and-solve pass over stable groups

All occurrences count toward the setup budget. The signed-block part
of the cost is bounded independently by the running balance. Neither
calculation assumes that a matched pair was unique.
-/
namespace CVPRelease.OnlineLimit
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw)
open Spec (Basis Coeff)
open Twice (Pair selectPairs prepare)
open TileRows (chosen key hashPairs)
open DenseCoeff (keyLaw)
open LinftySVP.Algorithm (Program State)
open FlagImage (Stage)

variable {m n k : ℕ}

/-- The tally counts occurrences. A repeated record is charged on
every occurrence, even if deduplication removes every copy but one. -/
theorem count_sum (raw : List (Pair n)) :
    ((chosen raw).map fun d => (selectPairs raw d).length).sum = raw.length := by
  have count (ps : List (Pair n)) (I : Finset (Coeff n)) (ok : ∀ p ∈ ps, key p ∈ I) :
      ∑ d ∈ I, (selectPairs ps d).length = ps.length := by
    induction ps with
    | nil => simp [selectPairs]
    | cons p ps ih =>
      have mem := ok p List.mem_cons_self
      have split (d) : (selectPairs (p::ps) d).length =
          (if key p = d then 1 else 0) + (selectPairs ps d).length := by
        have t : ((List.finRange n).all fun j => decide (Twice.label p.1 p.2 j = d j)) =
            decide (key p = d) := by
          rw [Bool.eq_iff_iff]
          simp [key,funext_iff]
        by_cases eq : key p = d
        · simp [selectPairs,t,eq,Nat.add_comm]
        · simp [selectPairs,t,eq]
      simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left mem,
        ih (fun p hp => ok p (List.mem_cons_of_mem _ hp)),List.length_cons]
      omega
  rw [← List.sum_toFinset _ (TileRows.chosen_nodup raw)]
  refine count raw _ ?_
  rintro ⟨a,b⟩ h
  exact List.mem_toFinset.mpr (TileRows.mem_chosen.mpr ⟨a,b,h,rfl⟩)

theorem groups_le (raw : List (Pair n)) : (chosen raw).length ≤ raw.length := by
  rw [chosen,Twice.map_keepRows]
  exact (List.dedup_sublist _).length_le.trans_eq (List.length_map _)

def preparation (raw : List (Pair n)) (unit : ℕ) (d : Coeff n) :=
  ((selectPairs raw d).length + 1)*unit

theorem overhead (raw : List (Pair n)) (unit : ℕ) :
    ((chosen raw).map (preparation raw unit)).sum ≤ 2*raw.length*unit := by
  have step (ds : List (Coeff n)) :
      (ds.map (preparation raw unit)).sum =
      ((ds.map fun d => (selectPairs raw d).length).sum + ds.length)*unit := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons,List.sum_cons,ih,preparation,← Nat.add_mul,
        List.map_cons,List.sum_cons,List.length_cons]
      congr 1
      omega
  rw [step,count_sum]
  exact Nat.mul_le_mul_right unit (by have := groups_le raw;omega)

theorem tile_eq (c : Schedule) (A : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (h : Coeff n) (v : ℕ) (raw : List (Pair n)) (d : Coeff n) :
    let C := prepare A t t₁ t₂
    let ps := selectPairs raw d
    debit A t t₁ t₂ c h v raw d = Meter.tile c n * TileCount.volume n v
      ((Twice.keepRows (C.midRow h) ps).length,(Twice.keepRows C.diffRow ps).length) := rfl

abbrev Cursor (n : ℕ) := List (Coeff n) → ℕ → Option (Coeff n) → State → Prop
abbrev End (n : ℕ) := Option (Coeff n) → State → Prop

noncomputable def engine (H Z : Program) (c : Schedule) (T : ℕ → ℕ)
    (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (ys : List (Coeff n)) (raw : List (Pair n)) (groupFee tileFee done : ℕ)
    (input : Cursor n) (output : End n) :
    Plan (Coeff n) (Option (Coeff n)) (Option (Coeff n)) (Coeff n) where
  host := H
  ask := keyLaw A t t₁ t₂ h ys Z T raw
  update := improve A t
  answer := id
  cost := debit A t t₁ t₂ c h ys.length raw
  setup := preparation raw groupFee
  unit := tileFee
  exitCost := done
  input := input
  output := output

/-- This is the branch after the first rejection test. The physical
cases concern one item at a time. In particular no total, guessed
number of blocks, or trial result is needed on entry. -/
theorem groups (H Z : Program) (c : Schedule) (T : ℕ → ℕ)
    (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (φ : Draw k n) (s : State)
    (groupFee tileFee done : ℕ) (input : Cursor n) (output : End n) :
    let raw := hashPairs φ xs
    let fixed := xs.length+ys.length+raw.length
    let b := Meter.limit c n - fixed
    let E := engine H Z c T A t t₁ t₂ h ys raw groupFee tileFee done input output
    fixed ≤ Meter.limit c n → E.Cases → input (chosen raw) b none s →
    ∃ μ, Stage H s (2*raw.length*groupFee+b*tileFee+done)
      (DenseCoeff.onDrawWith c A t t₁ t₂ h xs ys (DenseCoeff.interpret n Z T) φ)
      output μ := by
  intro raw fixed b E allowed cases init
  obtain ⟨μ,path⟩ := E.execute cases _ _ _ _ init
  rw [← onDraw,online]
  rw [ite_eq_left allowed]
  exact ⟨μ,SearchFork.weaken path (Nat.add_le_add_right
    (Nat.add_le_add_right (overhead raw groupFee) _) _)⟩

#print axioms count_sum
#print axioms groups_le
#print axioms overhead
#print axioms tile_eq
#print axioms groups
end CVPRelease.OnlineLimit
