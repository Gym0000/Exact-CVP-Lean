import ExactCVP.ReleaseGroupLoadResident

/-! # A single window for every visit in an online traversal -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- This upper bound on the working set is independent of the cursor.
The machine still publishes the actual frontier at the selected length. -/
def common (b : Bases) (r m w : ℕ) : Window :=
  ⟨258, b.next r r m, max (DistinctRows.width r m w) w, by decide⟩

variable {l w : ℕ}

theorem next_mono (le : l ≤ r) : b.next r l m ≤ b.next r r m := by
  have := Nat.mul_le_mul_right m le
  rw [next_eq, next_eq]
  omega

theorem common_width {c : ℕ} (le : l ≤ r) (hw : c ≤ w) :
    DistinctRows.width l m c ≤ (common b r m w).width := by
  apply (DualDedup.width_mono hw).trans
  apply le_trans _ (le_max_left ..)
  rw [DistinctRows.width_eq, DistinctRows.width_eq]
  exact max_le_max le_rfl (Nat.size_le_size le)

/-- This version accepts any upper bound on signed words, shared by all
groups. The budget is proportional to the chosen group's actual length. -/
theorem uniform_exact (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length)
    (wide : sourceWidth C A h p ≤ w) :
    let d := (chosen raw)[j]
    ∃ z k, Visit (common b raw.length m w) b j raw d C A h p s z k := by
  have len := GroupSlice.positions_le raw (chosen raw)[j]
  obtain ⟨mid, delta⟩ := max_le_iff.mp ((selected_width C A h p (chosen raw)[j]).trans wide)
  exact exact_in a hj (next_mono len) (wide.trans (le_max_right ..))
    (common_width len mid) (common_width len delta)

theorem uniform_runs (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length)
    (wide : sourceWidth C A h p ≤ w) :
    let d := (chosen raw)[j]
    let ids := sliceIDs raw d p
    let U := common b raw.length m w
    Runs U groupLoad s (((selectPairs raw d).length+1)*rate m w)
      (writes b raw.length (mids C A h ids) (deltas C A ids))
      (fun z => Entry b j raw C A h p z ∧ Handoff b j raw d C h p z ∧
        ∃ k, Visit U b j raw d C A h p s z k) := by
  obtain ⟨z, k, path⟩ := uniform_exact a hj wide
  have bound := path.bound.trans (ticks_le ((selected_width C A h p (chosen raw)[j]).trans wide))
  rw [GroupSlice.positions_length] at bound
  exact ⟨z, k, path.path.steps, bound, ⟨path.entry, path.handoff, k, path⟩,
    path.path.frame, path.path.writes⟩

/-- Price the entire allowance in this common window at a shared code
ceiling. The number of raw records only affects the bit budget via F. -/
theorem common_price (space : Space b r g m) (l w L : ℕ) :
    (common b r m w).unit L * ((l+1)*rate m w) ≤
      (l+1)*polynomial m w (addressBits (max b.F L)) := by
  let U := common b r m w
  have dual := space.dual (le_refl r)
  have pass := DualDedup.pass_layout (W := U) dual.mid dual.pairs
    (DualDedup.le_advance (advance (b.work r m) r m) r m)
  have sized : U.width ≤ max (DistinctRows.width r m w) w := le_rfl
  have cap : addressBits (max U.hi L) ≤ addressBits (max b.F L)+5 :=
    (Nat.size_le_size (max_le_max (le_refl U.hi) (Nat.le_add_right L 779))).trans
      (space.address_le (le_refl r) L)
  have words := DistinctRows.env_width pass.rows sized L
  rw [polynomial, Nat.mul_left_comm (l+1)]
  apply Nat.mul_le_mul_right
  change U.unit L ≤ _
  unfold Window.unit LinftySVP.Layered.price price
  unfold DistinctRows.wordBound at words
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- Aggregate the actual common-window instruction allowances, including
the fifteen setup operations for every visit. -/
theorem common_total (space : Space b raw.length (chosen raw).length m) (w L : ℕ) :
    let U := common b raw.length m w
    ((chosen raw).map (fun d =>
      U.unit L * (((selectPairs raw d).length+1)*rate m w))).sum ≤
      2*raw.length*polynomial m w (addressBits (max b.F L)) := by
  apply le_trans _ (OnlineLimit.overhead raw (polynomial m w (addressBits (max b.F L))))
  generalize chosen raw = ds
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (common_price space _ _ _) ih

#print axioms common
#print axioms uniform_exact
#print axioms uniform_runs
#print axioms common_price
#print axioms common_total

end CVPRelease.GroupLoad
