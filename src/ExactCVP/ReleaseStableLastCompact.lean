import ExactCVP.ReleaseStableLastMark

/-!
# Forward compaction

In each iteration the ID is the increasing sweep index. The flag, not
the ID, is the branch guard. ID zero can therefore be emitted normally.
The output prefix has the order of the filtered prefix of finRange.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u ids out : ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {i : Fin u}
variable {before : Memory}

/-- The read-only interface of the forward sweep. -/
structure Marked (ids out : ℕ) (ys : List (Fin u)) (m : Memory) : Prop where
  args : Args m ids out u
  flags : Flags ids ys m

theorem Marked.frame (h : Marked ids out ys m) (buf : Buffers w ids out u)
    (fr : SameOutside (Distinct.scanWrites out u) m s) : Marked ids out ys s :=
  ⟨h.args.frame buf.dest.high fr, fun j =>
    (scan_other buf.work.high (apart_symm.mp buf.sep) fr j.isLt).trans (h.flags j)⟩

/-- Copy the index using the sweep's unit and read its flag. -/
def inspectOps : Ops :=
  [.mul r[24] r[20] r[23], .add r[27] r[201] r[20], .load r[27] r[27]]

def visit : Text := .seq (block inspectOps) (.whilePos r[27] (block Distinct.emitOps))
def compact : Text := Radix.sweep visit

theorem compact_clean : coinFree (lowered compact) = true := rfl

theorem inspect_run (buf : Buffers w ids out u) (data : Marked ids out ys m)
    (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1) :
    Runs w (block inspectOps) m 3 Radix.auxRegs
      (fun v => v 24 = (i.val : ℤ) ∧ v 27 = if i ∈ ys then 1 else 0) := by
  have lo := buf.work.high
  have hi := buf.work.bound
  have addr : ((ids : ℤ)+(i.val : ℤ)).toNat = ids+i.val := by omega
  have ne (j : ℕ) (hj : j ≤ 256) : ids+i.val ≠ j := by omega
  have wp : addressBits ids ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wa : bits ((ids : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := ids+i.val) (by omega)
  have wf : bits (m (ids+i.val)) ≤ (w.env 0).width := by
    rw [data.flags i]
    split
    · exact w1
    · exact Nat.zero_le _
  apply Runs.block
  · simp [inspectOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, idx, one, data.args.work,
      addr, ne, wp, wi, w1, wa, wf]
    omega
  · simp [inspectOps, writesIn, Named.Op.lower, Op.writeAddress, Radix.auxRegs]
  · simp [inspectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, one,
      data.args.work, addr, ne, data.flags i]

/-- The emitter uses only the destination of this layout. Both read ranges
may be the same flag array. -/
theorem Buffers.flagLayout (buf : Buffers w ids out u) (ys : List (Fin u)) :
    Distinct.Layout w ids ids out (fun i : Fin u => if i ∈ ys then 1 else 0) := by
  have sep : Radix.Separate w ids out u := ⟨buf.work.high, buf.work.bound, buf.sep⟩
  refine ⟨sep, sep, buf.dest.high, buf.dest.bound, ?_⟩
  intro i
  have room := buf.work.room
  have fit := address_word (w := w) (i := 1) (by omega)
  split
  · exact fit
  · exact Nat.zero_le _

/-- The guard executes at most one four-instruction emission and pays for
both control transfers on that path. -/
theorem visit_run (buf : Buffers w ids out u) (data : Marked ids out ys m)
    (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1)
    (h : Distinct.Buffer before out xs m) (space : xs.length < u) :
    Runs w visit m 13 (Radix.inner out u)
      (Distinct.Buffer before out (if i ∈ ys then xs ++ [i] else xs)) := by
  have sub : Radix.auxRegs ∪ Radix.inner out u ⊆ Radix.inner out u :=
    Finset.union_subset (Radix.aux_inner ..) (Finset.Subset.refl _)
  refine Runs.mono ?_ sub (le_refl 13) (fun _ _ hv => hv)
  apply (inspect_run buf data idx one).seq (j := 10)
  rintro v fr ⟨id, flag⟩
  have high := buf.dest.high
  have keep := h.keep high (fr.mono Finset.subset_union_right)
  have dest := (fr 204 (by simp [Radix.auxRegs])).trans data.args.dest
  have unit := (fr 23 (by simp [Radix.auxRegs])).trans one
  have room := buf.work.room
  have width : bits (v 27) ≤ (w.env 0).width := by
    rw [flag]
    split
    · exact address_word (i := 1) (by omega)
    · exact Nat.zero_le _
  apply Distinct.guarded_run room (by simp [Radix.inner]) width
  · intro z hz
    exact hz.keep high ((SameOutside.refl Distinct.working z).update
      (by simp [Distinct.working, Radix.motion]) 1)
  · intro off
    have miss : i ∉ ys := by
      intro hit
      simp [flag, hit] at off
    rw [ite_eq_right miss]
    exact keep
  · intro on
    have hit : i ∈ ys := by
      by_contra miss
      simp [flag, miss] at on
    rw [ite_eq_left hit]
    refine (Distinct.emit_run (buf.flagLayout ys) dest space keep.count id unit).mono
      (Distinct.store_inner space) le_rfl ?_
    rintro z fr' ⟨last, num, zero⟩
    exact ⟨keep.snoc high fr' last num, zero⟩

/-- The count starts at the zero left by scatter. The prefix and count
advance together and the suffix beyond the final count remains unchanged. -/
theorem compact_run (buf : Buffers w ids out u) (data : Marked ids out ys m)
    (zero : m 22 = 0) :
    Runs w compact m (18*u+6) (Distinct.scanWrites out u)
      (Distinct.Buffer m out (inOrder ys)) := by
  let kept (k : ℕ) := ((List.finRange u).take k).filter (flagged ys)
  let I (k : ℕ) (v : Memory) := Marked ids out ys v ∧ Distinct.Buffer m out (kept k) v
  have init : I 0 m := by
    refine ⟨data, ?_, ?_, fun _ _ _ => rfl⟩
    · simp [kept, Radix.IDs]
    · simpa [kept] using zero
  have stable : ∀ j {v z}, SameOutside Radix.motion v z → I j v → I j z := by
    rintro j v z fr ⟨read, written⟩
    exact ⟨read.frame buf (fr.mono Finset.subset_union_left),
      written.keep buf.dest.high (fr.mono Finset.subset_union_left)⟩
  have step : ∀ j, j < u → ∀ v, v 20 = (j : ℤ) → v 23 = 1 → I j v →
      Runs w visit v 13 (Radix.inner out u) (I (j+1)) := by
    rintro j hj v idx one ⟨read, written⟩
    have space : (kept j).length < u := by
      apply List.filter_sublist.length_le.trans_lt
      rw [List.length_take]
      omega
    have lt : j < (List.finRange u).length := by simpa using hj
    have id : v 20 = ((List.finRange u)[j].val : ℤ) := by simpa using idx
    apply (visit_run buf read id one written space).result
    intro z fr hz
    refine ⟨read.frame buf (fr.mono Finset.subset_union_right), ?_⟩
    have update : kept (j+1) = if (List.finRange u)[j] ∈ ys then
        kept j ++ [(List.finRange u)[j]] else kept j := by
      unfold kept
      rw [Distinct.take_step lt, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, flagged_iff]
      split <;> simp
    rw [update]
    exact hz
  rw [show 18*u+6 = 3+(u*((13+2)+3)+3) by omega]
  apply (Radix.sweep_run I buf.dest.room buf.dest.count buf.dest.high data.args.rows init
    stable step).result
  intro z _ hz
  have full : (List.finRange u).take u = List.finRange u :=
    List.take_of_length_le (by simp)
  simpa only [kept, inOrder, full] using hz.2

end CVPRelease.StableLast
