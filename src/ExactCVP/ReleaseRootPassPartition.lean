import ExactCVP.ReleaseRootPassLoads

/-! Coverage of the whole allocation and exact per-key occupancy of a prefix. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

/-- Even without a resident sorted buffer the canonical ranks certify a
partition of all u offsets. The permutation here is only a proof witness. -/
theorem canonical_partition (f : Fin u → ℕ) :
    ∃ ys, Slots.Partition f ys (Slots.home f) := by
  let b := ((List.finRange u).map f).sum
  have bound (i : Fin u) : f i < 2^b := by
    have le : f i ≤ b := List.single_le_sum (fun _ _ => Nat.zero_le _) (f i) (by simp)
    exact le.trans_lt Nat.lt_two_pow_self
  exact ⟨_,Slots.home_partition (Slots.Ordered.radix bound (List.Perm.refl _))⟩

theorem cover (f : Fin u → ℕ) (hk : k < u) :
    ∃! x, ∃ i, x = Slots.home f i ∧
      k ∈ rg (Slots.home f i) (Slots.multiplicity f (f i)) := by
  obtain ⟨_,part⟩ := canonical_partition f
  exact part.cover k hk

theorem prefix_count (ha : a.Exact f) (side : Fin u → Bool) (i : Fin u) (k : ℕ) :
    (earlier a side k (a.addr i) false).length + (earlier a side k (a.addr i) true).length =
      (((List.finRange u).take k).filter fun l => f l == f i).length := by
  unfold earlier
  generalize (List.finRange u).take k = xs
  induction xs with
  | nil => rfl
  | cons l ls ih =>
    by_cases eq : f l = f i
    · have addr := (ha.addr_eq l i).mpr eq
      simp at ih; cases h : side l <;> simp [addr,h,eq] <;> omega
    · have ne := mt (ha.addr_eq l i).mp eq
      simpa [ne,eq] using ih

theorem full_count (r : Ranks a f) (side : Fin u → Bool) (i : Fin u) :
    (earlier a side u (a.addr i) false).length + (earlier a side u (a.addr i) true).length =
      Slots.multiplicity f (f i) := by
  rw [prefix_count r.equal, List.take_of_length_le List.length_finRange.le]
  rfl

/-- At return the sum in the two physical counters includes every
consumed trigger of that key, independent of clipping. -/
theorem Result.counted (res : Result p a side B m) (r : Ranks a f) (i : Fin u) :
    m (slot p (a.addr i) false) + m (slot p (a.addr i) true) =
      ((((List.finRange u).take (rootPass a side B).events).filter fun l => f l == f i).length : ℤ) := by
  rw [res.cells.counts,res.cells.counts,← Int.natCast_add,prefix_count r.equal]

/-- Half-open destination bound within the home interval for the trigger. -/
theorem destination (r : Ranks a f) (p : Bases) (side : Fin u → Bool) (i : Fin u) :
    let q := p.tmp + 2*u + (side i).toNat*u
    dest p a side i = q + a.home i + used a side i ∧
    dest p a side i ∈ rg (q+a.home i) (Slots.multiplicity f (f i)) ∧
    q + a.home i + Slots.multiplicity f (f i) ≤ q+u := by
  have bound : a.home i + Slots.multiplicity f (f i) ≤ u := r.bound i
  have lt : used a side i < Slots.multiplicity f (f i) := earlier_lt r.equal side i
  have eq : dest p a side i =
      p.tmp + 2*u + (side i).toNat*u + a.home i + used a side i := by
    unfold dest base slot
    cases h : side i <;> simp [Layout.addr] <;> omega
  dsimp only
  rw [eq,mem_rg]
  omega

end CVPRelease.RootPass
