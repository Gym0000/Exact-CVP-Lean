import ExactCVP.ReleaseOtherRowsPipeline

/-! # Empty lists, zero-dimensional buffers and repeated occurrences -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (row_disj)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}


/-- With no occurrences, only the setup and final failed test execute.
Neither the source data nor any width bound is needed. The sharper frame
even protects the work vector. -/
theorem empty (l : Layout W b 0 m n) (d : Args b 0 m n s) :
    Runs W rowsText s 7 (insert 256 setupWrites) (fun z =>
      Args b 0 m n z ∧ ∀ j, 256 < j → z j = s j) ∧
    PrefixIn rowsText s 7 (insert 256 setupWrites) ∧
    Edge.Observed rowsText s [none,none,none,none,none,none,none] := by
  obtain ⟨t, init, _, cnt⟩ := setup_exact l d
  have off : ¬0 < t 232 := by omega
  have wide : bits (t 232) ≤ (W.env 0).width := by rw [cnt]; exact Nat.zero_le _
  have ctrl : ctl ∈ insert 256 setupWrites := by decide
  have last : ExactRun W (.whilePos 232 (.seq (block advance) rowText)) t
      (t.update ctl 1) 3 (insert 256 setupWrites) :=
    ⟨Steps.whileDone off l.work.room wide, (SameOutside.refl _ t).update ctrl 1,
      prefixIn_whileDone off ctrl⟩
  have path := (init.enlarge (Finset.subset_insert ..)).seq last
  have keep : Args b 0 m n (t.update ctl 1) := by
    constructor <;> refine (path.frame _ (by decide)).trans ?_
    · exact d.num
    · exact d.cols
    · exact d.matrix
    · exact d.work
    · exact d.rows
    · exact d.second
    · exact d.out
    · exact d.count
    · exact d.shift
  have first : Edge.Observed (block setup) s [none,none,none,none] :=
    Edge.Observed.ops _ (by simp [setup, Named.Op.lower]) rfl
  have stop : Edge.Observed (.whilePos 232 (.seq (block advance) rowText)) t [none,none,none] := by
    intro P y mem live code
    have placed : At P y.pc (fragment ctl
        (.whilePos 232 (lowered (.seq (block advance) rowText))) y.pc) := code
    obtain ⟨head, exitAt, _, _⟩ := placed.whileParts
    let x := testState 232 (y.pc+3) y
    have no : ¬0 < y.mem 232 := mem.symm ▸ off
    have pc : x.pc = y.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, no]
    have exitCode : At P x.pc [.const ctl 1,
        .jmpPos ctl (y.pc + (lowered (.seq (block advance) rowText)).size + 5)] := pc.symm ▸ exitAt
    exact (Chunks.Follows.jump head).append (test_run live head)
      (Chunks.Follows.transfer (s := x) rfl exitCode)
  exact ⟨path.runs ⟨keep, fun j hi => path.frame j (by
    simp only [setupWrites, Finset.mem_insert, Finset.mem_singleton]; omega)⟩,
    path.writes, first.seq init rfl stop⟩

/-- An empty dot product still has a full target correction for every output. -/
theorem no_columns {D : Twice.Cleared m 0} {B : IntTable v 0} {g : Fin 0 → ℤ}
    (l : Layout W b v m 0) (d : Entry b D B g s) (a : Bounds w D B g)
    (wide : 3*(w+2) ≤ W.width) :
    Runs W rowsText s (7+v*(25+m*27)) (writes b v m 0) (fun z =>
      Entry b D B g z ∧ ∀ (i : Fin v) (j : Fin m),
        z (b.out+i.val*m+j.val) = -(2*D.second j)) := by
  obtain ⟨_, path, res, _⟩ := rows_exact l d a wide
  rw [rate] at path
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at path
  refine path.runs ⟨res.input, ?_⟩
  intro i j
  rw [res.out i j]
  simp [values, Twice.Cleared.V', Twice.Cleared.image_eq]

/-- With no output coordinates, the program still builds each lifted row.
All high words except the reused vector are invariant. -/
theorem no_rows {D : Twice.Cleared 0 n} (l : Layout W b v 0 n) (d : Entry b D Y h s)
    (a : Bounds w D Y h) (wide : 3*(w+2) ≤ W.width) :
    Runs W rowsText s (7+v*(25+12*n)) (writes b v 0 n) (fun z =>
      Result b D Y h z ∧ ∀ j, 256 < j → j ∉ rg b.work n → z j = s j) := by
  obtain ⟨_, path, res, _⟩ := rows_exact l d a wide
  rw [rate] at path
  simp only [Nat.zero_mul, Nat.add_zero] at path
  exact path.runs ⟨res, fun j hi free => (preserved l path.frame).high j hi free (by simp [rg])⟩

theorem both_zero {D : Twice.Cleared 0 0} {B : IntTable v 0} {g : Fin 0 → ℤ}
    (l : Layout W b v 0 0) (d : Entry b D B g s) (wide : 6 ≤ W.width) :
    Runs W rowsText s (7+v*25) (writes b v 0 0) (fun z =>
      Result b D B g z ∧ ∀ j, 256 < j → z j = s j) := by
  have a : Bounds 0 D B g :=
    ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  obtain ⟨_, path, res, _⟩ := rows_exact l d a wide
  rw [rate] at path
  simp only [Nat.zero_mul, Nat.add_zero] at path
  exact path.runs ⟨res, fun j hi => (preserved l path.frame).high j hi (by simp [rg]) (by simp [rg])⟩

/-- Equal rows at distinct indices still occupy disjoint output slices. -/
theorem Result.duplicate (d : Result b C Y h z) (i k : Fin v) (ne : i ≠ k) (eq : Y i = Y k) :
    Disjoint (rg (b.out+i.val*m) m) (rg (b.out+k.val*m) m) ∧
    (∀ j : Fin m, z (b.out+i.val*m+j.val) = z (b.out+k.val*m+j.val)) ∧
    (∀ j : Fin n, z (b.rows+i.val*n+j.val) = z (b.rows+k.val*n+j.val)) := by
  refine ⟨row_disj _ _ ne, ?_, ?_⟩
  · intro j
    rw [(d.at_index i).2 j, (d.at_index k).2 j, eq]
  · intro j
    rw [d.input.rows i j, d.input.rows k j, eq]

#print axioms empty
#print axioms no_columns
#print axioms no_rows
#print axioms both_zero
#print axioms Result.duplicate

end CVPRelease.OtherRows
