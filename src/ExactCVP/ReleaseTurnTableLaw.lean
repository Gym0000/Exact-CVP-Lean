import ExactCVP.ReleaseTurnTableDecode

/-! # Ordered laws, stable minima and accepted grid positions -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose


open Spec (Basis Coeff)
open CVP.Parameters (Schedule cold hot)

variable {X Y N f m n : ℕ} {u : Memory} {xs ys : List Grid.Width}
variable {α β : Type*}

theorem Result.pair_laws (out : Result X xs.length Y ys.length N f u)
    (left : WordsAt u X (GridRAM.pack xs)) (right : WordsAt u Y (GridRAM.pack ys))
    (D : Grid.Width → PMF α) (H : Grid.Width → Grid.Width → PMF α) (z : α) :
    decode u D H (PMF.pure z) = FirstFold.pairPruned D H xs ys N z :=
  out.decode_eq left right D H (PMF.pure z)

/-- Read the two scale fractions only for the relevant fields of each request. -/
noncomputable def actions (s : ℕ → ℤ) (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (z : α) :=
  decode s (D ∘ GridSolve.decode)
    (fun x y => H (GridSolve.decode x) (GridSolve.decode y)) (PMF.pure z)

theorem Result.laws (out : Result X xs.length Y ys.length N f u)
    (left : WordsAt u X (GridRAM.pack xs)) (right : WordsAt u Y (GridRAM.pack ys))
    (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (z : α) :
    actions u D H z = FirstFold.pairPruned D H
      (xs.map GridSolve.decode) (ys.map GridSolve.decode) N z := by
  rw [actions, out.decode_eq left right, FirstFold.pairPruned]
  simp only [List.map_map, List.flatMap_map, FirstFold.blockActs]

/-- Characterization on supported outcome lists, including empty axes
and zero copies. All occurrences before the winner score strictly worse. -/
theorem first_ties [LinearOrder β] (score : α → β) (s : ℕ → ℤ)
    (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (z a : α) :
    some a ∈ (FirstFold.run score (actions s D H z)).support ↔
      ∃ l ∈ (FirstFold.seqP (actions s D H z)).support,
        ∃ (i : ℕ) (hi : i < l.length), l[i] = a ∧
          (∀ j (hj : j < l.length), score a ≤ score l[j]) ∧
          ∀ j (hj : j < i), score a < score (l[j]'(hj.trans hi)) := by
  rw [FirstFold.run, PMF.support_map, Set.mem_image]
  simp only [FirstFold.firstMin_eq_some_iff_getElem]

theorem Result.merge [LinearOrder β] (out : Result X xs.length Y ys.length N f u)
    (left : WordsAt u X (GridRAM.pack xs)) (right : WordsAt u Y (GridRAM.pack ys))
    (score : α → β) (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (z : α) (pos : 0 < N) :
    FirstFold.run score (actions u D H z) =
      (FirstFold.pairMerge score D H (xs.map GridSolve.decode)
        (ys.map GridSolve.decode) N z).map some := by
  rw [out.laws left right, FirstFold.pairMerge_flat_pruned _ _ _ _ _ _ _ pos]

/-- Filter the original pair list, preserving both order and representation. -/
def accepted (A : Basis m n) (d : ℕ) : List Grid.Width :=
  (GridRAM.output A).filter (GridSolve.allowed A d ∘ GridSolve.decode)

theorem accepted_eq (A : Basis m n) (d : ℕ) :
    (accepted A d).map GridSolve.decode = GridSolve.positions A d := by
  rw [GridSolve.positions, GridSolve.widths, List.filter_map]
  rfl

theorem accepted_length (A : Basis m n) (d : ℕ) :
    (accepted A d).length = (GridSolve.positions A d).length := by
  rw [← accepted_eq, List.length_map]

variable (A : Basis m n) (t : Fin m → ℚ) (b : Schedule) (us : List (Coeff n))
  (search : Warm.Search n PMF)

theorem Result.grid_order
    (out : Result X (accepted A (cold b n)).length Y (accepted A (hot b n)).length
      (GridSolve.blockSize b n * 4) f u)
    (left : WordsAt u X (GridRAM.pack (accepted A (cold b n))))
    (right : WordsAt u Y (GridRAM.pack (accepted A (hot b n)))) :
    actions u (GridOrder.directLaw A t b us) (GridOrder.trialLaw A t b us search) 0 =
      GridOrder.turns A t b us search := by
  rw [out.laws left right, accepted_eq, accepted_eq]
  rfl

theorem Result.walk
    (out : Result X (accepted A (cold b n)).length Y (accepted A (hot b n)).length
      (GridSolve.blockSize b n * 4) f u)
    (left : WordsAt u X (GridRAM.pack (accepted A (cold b n))))
    (right : WordsAt u Y (GridRAM.pack (accepted A (hot b n)))) :
    GridSolve.walk A t RecPlan.fair b us search =
      (FirstFold.seqP (actions u (GridOrder.directLaw A t b us)
        (GridOrder.trialLaw A t b us search) 0)).map (CleanList.choose A t) := by
  rw [out.grid_order A t b us search left right, GridOrder.order]

/-- The view v can be the entry memory, so that the movement stream is
interpreted in its original state. It can equally be the exit memory. -/
theorem Result.grid_args (v : ℕ → ℤ)
    (out : Result X (accepted A (v 121).toNat).length Y (accepted A (v 120).toNat).length
      (v 125).toNat f u)
    (left : WordsAt u X (GridRAM.pack (accepted A (v 121).toNat)))
    (right : WordsAt u Y (GridRAM.pack (accepted A (v 120).toNat))) :
    actions u (GridArgs.directCall A t RecPlan.fair v)
      (fun x => GridArgs.hotTrial A t RecPlan.fair v search (GridArgs.margin v x)) 0 =
      GridArgs.turns A t v search := by
  rw [out.laws left right, accepted_eq, accepted_eq]
  rfl

#print axioms Result.pair_laws
#print axioms Result.laws
#print axioms Result.merge
#print axioms first_ties
#print axioms accepted
#print axioms Result.grid_order
#print axioms Result.walk
#print axioms Result.grid_args

end CVPRelease.TurnTable
