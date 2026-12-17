import ExactCVP.ReleaseGroupBuildTake

/-! # One real caller from original arrays through a requested group -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {j k g : ℕ} {t : State} {P : Program}

def combinedTicks (r v m n k : ℕ) := ticks r v m n + (7 + GroupSlice.ticks k m)

def combinedWrites (x : Sources) (r v m n g k : ℕ) :=
  writes x r v m n g ∪ (plan x r v m n).takeWrites r m k

/-- The cut memories witness the real build and the seven instructions
preparing the subsequent call. No frame update is inserted between paths. -/
def Selected (W : Window) (x : Sources) (C : Twice.Cleared m n) (A : IntTable u n)
    (Y : IntTable v n) (h : Fin n → ℤ) (p : Pairs r u) (j : ℕ) (hj : j < groups A p)
    (s z : Memory) : Prop :=
  ∃ c y t, t ≤ ticks r v m n ∧ ExactRun W buildText s c t (writes x r v m n (groups A p)) ∧
    Result x C A Y h p s c ∧
    ExactRun W takeText c z (7 + GroupSlice.ticks (selectedCount A p j hj) m)
      ((plan x r v m n).takeWrites r m (selectedCount A p j hj)) ∧
    Taken W x C A Y h p j hj c y z

/-- Run the entire build, then extract an arbitrary valid group. The
index is the only additional port. The caller supplies no output bases. -/
theorem build_then_slice (b : Space x u r v m n) (e : Entry x C A Y h p s)
    (a : Bounds w C A Y h) (index : s 209 = (j : ℤ)) (hj : j < groups A p) :
    let W := sliceWindow x u r v m n w
    let k := selectedCount A p j hj
    Runs W buildAndSlice s (combinedTicks r v m n k) (combinedWrites x r v m n (groups A p) k)
      (Selected W x C A Y h p j hj s) := by
  have q := slice_room x u r v m n w
  obtain ⟨c, t, le, first, result⟩ := build_path b q e a
  obtain ⟨y, z, second, take⟩ := take_exact b q (le_max_left ..) result.toBuilt a
    (result.saved.index.trans index) hj
  have path := (first.enlarge Finset.subset_union_left).seq
    (second.enlarge Finset.subset_union_right)
  exact ⟨z, _, path.steps, Nat.add_le_add_right le _, ⟨c, y, t, le, first, result, second, take⟩,
    path.frame, path.writes⟩

theorem combined_ticks_le (small : k ≤ r) (v m n : ℕ) :
    combinedTicks r v m n k ≤ (r+v+1)*(rate m n + (7 + (16*m+61))) := by
  have a := (GroupSlice.ticks_le k m).trans
    (Nat.mul_le_mul_right _ (show k+1 ≤ r+v+1 by omega))
  rw [combinedTicks, Nat.mul_add (r+v+1) (rate m n), Nat.mul_add (r+v+1) 7]
  exact Nat.add_le_add (ticks_le ..) (Nat.add_le_add (by omega) a)

theorem combined_frame (hg : g ≤ r) (hk : k ≤ r)
    (fr : SameOutside (combinedWrites x r v m n g k) s z) (i : ℕ) (hi : 256 < i)
    (sep : i < x.d ∨ (plan x r v m n).next + sliceSpace r m ≤ i) : z i = s i := by
  apply fr
  intro hit
  rcases Finset.mem_union.mp hit with first | second
  · rcases write_location first with low | high
    · unfold Low at low
      omega
    · simp only [plan, sliceSpace] at high sep
      omega
  · rcases Finset.mem_union.mp second with regs | call
    · simp only [sliceRegs, Finset.mem_insert, Finset.mem_singleton] at regs
      omega
    · have step := Nat.mul_le_mul_right m hk
      simp only [GroupSlice.mem_writes, GroupSlice.outputs, Plan.slice, Plan.dest,
        GroupSlice.connect, plan, Finset.mem_union, mem_rg] at call
      simp only [plan, sliceSpace] at sep
      omega

def combinedProgram (pc : ℕ) := fragment ctl (lowered buildAndSlice) pc

def combinedTime (r v m n w a : ℕ) :=
  (r+v+1) * (unitBound n w a * (rate m n + (7 + (16*m+61))))

/-- Arbitrary placement of the end-to-end example caller. Its log cost
still has one linear factor in the two stream lengths together. -/
theorem build_then_slice_placed (b : Space x u r v m n) (e : Entry x C A Y h p t.mem)
    (a : Bounds w C A Y h) (index : t.mem 209 = (j : ℤ)) (hj : j < groups A p)
    (live : t.halted = false) (code : At P t.pc (combinedProgram t.pc)) :
    let W := sliceWindow x u r v m n w
    let k := selectedCount A p j hj
    ∃ z steps, Groups.Returned W (t.pc+523) P t buildAndSlice (combinedTicks r v m n k)
        (combinedWrites x r v m n (groups A p) k) (Selected W x C A Y h p j hj t.mem) z steps ∧
      z.time ≤ t.time + combinedTime r v m n w (inputBits x u v (t.pc+523)) ∧
      ∀ i ≤ steps, ∀ y ∈ (run P i t).support, ∀ a, 256 < a →
        (a < x.d ∨ (plan x r v m n).next + sliceSpace r m ≤ a) → y.mem a = t.mem a := by
  obtain ⟨z, steps, ret⟩ := Groups.placed (build_then_slice b e a index hj) live code
    (L := t.pc+523) (by rw [combined_size])
  have small := selected_le A p j hj
  refine ⟨z, steps, ret, ret.time.trans (Nat.add_le_add_left ?_ _), ?_⟩
  · rw [combinedTime, Nat.mul_left_comm]
    exact Nat.mul_le_mul (unit_le b _ _ le_rfl) (combined_ticks_le small ..)
  · exact fun i hi y hy => combined_frame (groups_le A p) small (ret.writes.frame i hi y hy)

#print axioms combinedProgram
#print axioms combinedTicks
#print axioms combinedTime
#print axioms build_then_slice
#print axioms combined_ticks_le
#print axioms combined_frame
#print axioms build_then_slice_placed

end CVPRelease.GroupBuild
