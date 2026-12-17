import ExactCVP.ReleaseDockSetup

/-!
# Normalization followed by physical pointer setup

The library witness records the dynamic instruction count of the shift
separately from the fixed suffix. Only the area beginning at the end of
the encoded block needs to be clean. The public entry theorem also accepts
cleanliness beginning at the caller's original base.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N src base w k : ℕ} {A B C : HighBits.Edge N} {m u v : Memory}

def ticks (N w : ℕ) := ShiftBlock.ticks w N + 18

theorem ticks_eq (N w : ℕ) :
    ticks N w = 117 * N^2 + 33*(w + 3*(N.log2+1) + 2) + 150 := by
  rw [ticks, ShiftBlock.ticks, ShiftBlock.edgeWidth, pow_two, Nat.add_assoc _ 132]

/-- No restriction on registers other than the three descriptors, and
no need to clear encoded cells that will be overwritten. -/
structure Resident (src base w : ℕ) (A B C : HighBits.Edge N) (m : Memory) : Prop where
  pos : 0 < N
  high : 258 ≤ src
  ordered : src + 3*(N*N) ≤ base
  regs : ShiftBlock.Registers src base N m
  signed : BlockABI.SignedAt m src A B C
  fa : Edge.FitsTable w A
  fb : Edge.FitsTable w B
  fc : Edge.FitsTable w C
  clean : Guest.Clean (dst base N) m

theorem resident (pos : 0 < N) (hs : 258 ≤ src) (ordered : src + 3*N*N ≤ base)
    (dim : m 210 = (N : ℤ)) (source : m 254 = (src : ℤ)) (dest : m 212 = (base : ℤ))
    (input : BlockABI.SignedAt m src A B C)
    (fa : ∀ i j, bits (A i j) ≤ w) (fb : ∀ i j, bits (B i j) ≤ w)
    (fc : ∀ i j, bits (C i j) ≤ w) (clean : Guest.Clean base m) :
    Resident src base w A B C m :=
  ⟨pos, hs, by rwa [Nat.mul_assoc] at ordered, ⟨dim,source,dest⟩, input, fa, fb, fc,
   fun i hi => clean i ((base_le_dst base N).trans hi)⟩

theorem Resident.low (a : Resident src base w A B C m) : 258 ≤ base :=
  a.high.trans ((Nat.le_add_right ..).trans a.ordered)

theorem Resident.shiftLayout (a : Resident src base w A B C m) :
    ShiftBlock.Layout (window base N w) src base N :=
  ⟨lt_of_lt_of_le (by decide) a.high, lt_of_lt_of_le (by decide) a.low,
    a.ordered.trans (base_le_dst base N), le_rfl, apart_disjoint (.inl a.ordered)⟩

/-- The exact write interval cannot reach the caller's tables or the future
fields, tape, wire and guest storage. This also applies to partial execution. -/
theorem Resident.keep (a : Resident src base w A B C m)
    (fr : SameOutside (writes base N) m u) : Resident src base w A B C u := by
  have low := a.low
  have hs := a.high
  have endSrc := a.ordered
  have same (i : ℕ) (hi : i ∈ rg src (3*(N*N))) : u i = m i := by
    rw [mem_rg] at hi
    exact fr i (by rw [mem_writes]; omega)
  have endBase := base_le_dst base N
  refine ⟨a.pos, hs, endSrc, ⟨?_, ?_, ?_⟩, ShiftBlock.signed_frame a.signed same,
    a.fa, a.fb, a.fc, ?_⟩
  · exact (fr 210 (by rw [mem_writes]; omega)).trans a.regs.dim
  · exact (fr 254 (by rw [mem_writes]; omega)).trans a.regs.srcPtr
  · exact (fr 212 (by rw [mem_writes]; omega)).trans a.regs.basePtr
  · intro i hi
    exact (fr i (by rw [mem_writes]; omega)).trans (a.clean i hi)

/-- The intermediate and final memories are shared by the exact library
traces, the operand bounds, and the postconditions. The count k belongs
only to the 244-instruction shift image. -/
structure Stages (src base w : ℕ) (A B C : HighBits.Edge N) (m u v : Memory) (k : ℕ) : Prop where
  start : Resident src base w A B C m
  count : k ≤ ShiftBlock.ticks w N
  shift : Edge.ExactRun (window base N w) ShiftBlock.text m u k (ShiftBlock.writes base N)
  shifted : ShiftBlock.Result src base w A B C u
  shiftReads : ShiftBlock.ReadsIn (window base N w) ShiftBlock.text m k
  suffix : Edge.ExactRun (window base N w) setup u v 18 setupWrites
  suffixReads : ShiftBlock.ReadsIn (window base N w) setup u 18
  result : Ready src base w A B C v

theorem stages (a : Resident src base w A B C m) :
    ∃ u v k, Stages src base w A B C m u v k := by
  obtain ⟨u, k, path, count, out, fr, pre, reads⟩ :=
    ShiftBlock.shift_checked a.pos a.shiftLayout a.regs a.signed a.fa a.fb a.fc (window_width ..)
  obtain ⟨v, tail, words, ptrs⟩ := setup_exact (room a.low out.heightBound) (scalars out)
  have kept := a.keep (frame_union_trans fr tail.frame)
  exact ⟨u, v, k, a, count, ⟨path, fr, pre⟩, out, reads, tail, words,
    ready a.low (keep_shift a.high a.low out tail.frame) ptrs kept.clean⟩

namespace Stages

variable (e : Stages src base w A B C m u v k)
include e

theorem full : Edge.ExactRun (window base N w) text m v (k + 18) (writes base N) :=
  ⟨e.shift.steps.seq e.suffix.steps, frame_union_trans e.shift.frame e.suffix.frame,
    prefixIn_seq e.shift.steps e.shift.writes e.suffix.writes⟩

theorem reads : ShiftBlock.ReadsIn (window base N w) text m (k + 18) :=
  ShiftBlock.ReadsIn.seq e.shift.steps e.shiftReads e.suffixReads

theorem checked : ShiftBlock.Checked (window base N w) text m (ticks N w) (writes base N)
    (Ready src base w A B C) :=
  ⟨v, k + 18, e.full.steps, Nat.add_le_add_right e.count 18, e.result,
    e.full.frame, e.full.writes, e.reads⟩

end Stages

/-- Composable full-text certificate for resident signed tables. -/
theorem runs (a : Resident src base w A B C m) :
    Runs (window base N w) text m (ticks N w) (writes base N) (Ready src base w A B C) := by
  obtain ⟨_, _, _, e⟩ := stages a
  exact e.checked.runs

/-- In the same caller memory a repeated invocation of this prefix may
reuse its old encoded block and all its old temporary register values. -/
theorem rerun (a : Resident src base w A B C m) :
    Runs (window base N w) text m (ticks N w) (writes base N) (fun v =>
      Ready src base w A B C v ∧ Resident src base w A B C v) :=
  (runs a).result fun _ fr out => ⟨out, a.keep fr⟩

#print axioms ticks
#print axioms resident
#print axioms Resident.keep
#print axioms stages
#print axioms Stages.full
#print axioms runs
#print axioms rerun

end CVPRelease.Dock
