import ExactCVP.ReleaseTrialAggregateGate

/-!
# Per-record interface for physical traces

The allowance at visit i uses just its three words in the table image.
It is a mathematical price, never a new RAM instruction. The last index
is the close and does not index the array.
-/
namespace CVPRelease.TrialAggregate

open LinftySVP.Algorithm (Memory Program State run)
open CVP.Parameters (Schedule Fits HasRate alpha)
open TrialFold (Fees fee bill)
open TurnTable (read readAt)
open Spec (Basis)
open CVPRelease.Flow (Exit)
open Finset (range)

variable {m n L X Y f a b N i j K w v F G : ℕ} {c : Schedule} {A : Basis m n}
    {s t : State} {P : Program} {q : Policy} {u : Memory} {ρ δ : ℝ}

def slot (u : ℕ → ℤ) (b : Fees) (i : ℕ) :=
  if i < (u 151).toNat then fee b (readAt u ((u 150).toNat + 3*i)) else b.done

theorem read_length (u : ℕ → ℤ) : (read u).length = (u 151).toNat := by
  rw [TurnTable.read,List.length_map,List.length_range]

theorem slot_eq (u : ℕ → ℤ) (b : Fees) : slot u b = allowance (read u) b := by
  funext k
  by_cases lt : k < (read u).length
  · have ok := lt
    rw [read_length] at ok
    rw [slot, ite_eq_left ok, allowance, dite_eq_left lt]
    simp only [TurnTable.read, List.getElem_map, List.getElem_range]
  · have stop := lt
    rw [read_length] at stop
    rw [slot, ite_eq_right stop, allowance, dite_eq_right lt]

theorem slot_total (tab : TurnTable.Result X a Y b N f u) (r : Fees) :
    ∑ k ∈ range ((u 151).toNat+1), slot u r k = bill r a b N := by
  rw [← read_length,slot_eq,sum_allowance,total_eq,table_prices tab]

/-- Different occurrences have disjoint triples even when both decoded
pointers agree. The final record ends at the returned frontier. -/
theorem forward (tab : TurnTable.Result X a Y b N f u)
    (lt : i < j) (le : j ≤ (u 151).toNat) :
    (u 150).toNat + 3*i + 3 ≤ (u 150).toNat + 3*j ∧
    (u 150).toNat + 3*j ≤ (u 212).toNat := by
  rw [tab.length, Int.toNat_natCast] at le
  rw [tab.base, tab.next, Int.toNat_natCast, Int.toNat_natCast]
  omega

theorem Step.of_run (path : t ∈ (run P K s).support)
    (room : G ≤ F + w * (q.offset n L + F.size + 1)^q.d)
    (fuel : K ≤ v * (q.offset n L + F.size + 1)^q.e)
    (time : t.time ≤ s.time + v * (q.offset n L + F.size + 1)^q.e) :
    Step P q n L s t F G K w v := by
  refine ⟨path,?_,?_,?_⟩
  · rw [allocation_eq]; exact room
  · rw [charge_eq]; exact fuel
  · rw [charge_eq]; exact time

theorem Step.of_adaptive {α : Type} {M : Adaptive.Host a α} {Z : Program}
    {T : ℕ → ℕ} {tree : Walk.Tree a α} {μ : PMF (Exit α)} {y : Exit α}
    (h : Adaptive.Run M Z T b tree s μ) (hy : y ∈ μ.support)
    (alloc : G ≤ F + allocation q n L w F)
    (fuel : (M.budget.total tree.depth).ticks ≤ charge q n L v F)
    (time : (M.budget.total tree.depth).time ≤ charge q n L v F) :
    Step M.program q n L s y.state F G y.ticks w v :=
  ⟨h.physical.physical y hy,alloc,(h.valid y hy).ticks.trans fuel,
    (h.valid y hy).clock.trans (Nat.add_le_add_left time _)⟩

/-- Both ports can be live simultaneously. A single allowance works
when each new pointer is bounded relative to its own previous value. -/
theorem both_grow (left : (t.mem 212).toNat ≤ (s.mem 212).toNat +
      allocation q n L w (s.mem 212).toNat)
    (right : (t.mem 225).toNat ≤ (s.mem 225).toNat +
      allocation q n L w (s.mem 225).toNat) :
    cursor .both t ≤ cursor .both s + allocation q n L w (cursor .both s) := by
  have mono : Monotone (fun x => x + allocation q n L w x) := by
    intro x y le
    dsimp only
    rw [allocation_eq,allocation_eq]
    exact Nat.add_le_add le (Nat.mul_le_mul_left _ (factor_mono _ _ (Nat.size_le_size le)))
  exact max_le (left.trans (mono (le_max_left ..))) (right.trans (mono (le_max_right ..)))

/-- One finite trace with actual fuel and clock observations. The entry
and close are included. Only the entry at word 212 is fixed. The port
sequence can switch to word 225 or track both. -/
theorem Built.path_bound (fit : Fits c ρ δ) (v : Valid c q)
    {z : ℕ → State} (built : Built c A L P s (z 0) X Y f)
    (p : ℕ → Port) (first : p 0 = .main) (ticks : ℕ → ℕ)
    (steps : ∀ i ≤ ((z 0).mem 151).toNat,
      let F := frontier p z i
      let G := frontier p z (i+1)
      let w := slot (z 0).mem (q.alloc.fees n L) i
      let rate := slot (z 0).mem (q.price.fees n L) i
      let base := q.offset n L + F.size + 1
      z (i+1) ∈ (run P (ticks i) (z i)).support ∧
      G ≤ F + w * base^q.d ∧ ticks i ≤ rate * base^q.e ∧
      (z (i+1)).time ≤ (z i).time + rate * base^q.e) :
    HasRate (width c q (initial c)) 0 ∧
    HasRate (combined c q s.pc) (1-alpha c) ∧
    ∀ i ≤ ((z 0).mem 151).toNat + 1,
      Prefix P c q (initial c) n L p z ticks
        (slot (z 0).mem (q.alloc.fees n L)) (slot (z 0).mem (q.price.fees n L)) i ∧
      TurnTable.ticks (lowCount A c) (highCount A c) (copies c n) +
        (∑ j ∈ range i, ticks j) ≤ combined c q s.pc n L ∧
      (z i).time ≤ s.time + combined c q s.pc n L := by
  refine ⟨v.width_rate fit (initial_rate fit),combined_rate fit v s.pc,?_⟩
  have h : Trace P q n L (read (z 0).mem) p z ticks
      (slot (z 0).mem (q.alloc.fees n L)) (slot (z 0).mem (q.price.fees n L)) := by
    refine ⟨?_,fun _ _ => by rw [slot_eq],fun _ _ => by rw [slot_eq]⟩
    intro i hi
    rw [read_length] at hi
    obtain ⟨path,room,fuel,time⟩ := steps i (Nat.le_of_lt_succ hi)
    exact Step.of_run path room fuel time
  intro i hi
  have pre := built.trace rfl first h i (by rw [read_length]; exact hi)
  have bound := pre.clock.trans (Nat.add_le_add_right built.path.time _)
  exact ⟨pre,Nat.add_le_add built.fuel pre.fuel,bound.trans_eq (Nat.add_assoc ..)⟩

#print axioms slot
#print axioms read_length
#print axioms slot_eq
#print axioms slot_total
#print axioms forward
#print axioms Step.of_run
#print axioms Step.of_adaptive
#print axioms both_grow
#print axioms Built.path_bound

end CVPRelease.TrialAggregate
