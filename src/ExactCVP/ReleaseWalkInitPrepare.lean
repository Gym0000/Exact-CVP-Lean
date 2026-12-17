import ExactCVP.ReleaseWalkInitCounter

/-! # Physical copies, level arithmetic, and entry to the first batch -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {w : Window} {m u : Memory} {N h tape p F : ℕ}

/-- Width obligations are only for words actually consumed by this text. -/
structure Room (w : Window) (N h p : ℕ) : Prop where
  high : 257 < w.hi
  draw : Walk.multiplierBits N h ≤ w.width
  ptr : p.size ≤ w.width

theorem room (N h p : ℕ) (high : 257 < F) : Room (window N h p F) N h p :=
  ⟨high, le_max_left _ _, le_max_right _ _⟩

theorem Room.wide (b : Room w N h p) : h + 13 ≤ (w.env 0).width := by
  have := (height_room N h).trans b.draw
  simp only [Window.env]
  omega

theorem Room.dim (b : Room w N h p) : N.size ≤ (w.env 0).width := by
  have hi := Nat.size_le_size (padSize_spec N h).1
  have side := WalkState.side_bits (padSize N h)
  have lim := b.draw
  rw [multiplier_length] at lim
  simp only [Window.env]
  omega

/-- The zero is in the goal register, away from the counter scratch. -/
structure Copied (m : Memory) (N h tape p : ℕ) : Prop where
  args : TapeRAM.WalkArgs m tape N h
  ht : m 240 = (h : ℤ)
  denom : m 214 = ((2^(h+3) : ℕ) : ℤ)
  goal : m 243 = 0
  wire : m 219 = (p : ℤ)

theorem Copied.frame {E : Finset ℕ} (a : Copied m N h tape p) (fr : SameOutside E m u)
    (keep : ∀ i, i = 200 ∨ i = 202 ∨ i = 203 ∨ i = 240 ∨ i = 214 ∨ i = 243 ∨ i = 219 →
      i ∉ E) : Copied u N h tape p := by
  exact ⟨⟨(fr _ (keep _ (by decide))).trans a.args.base,
    (fr _ (keep _ (by decide))).trans a.args.side,
    (fr _ (keep _ (by decide))).trans a.args.height⟩,
    (fr _ (keep _ (by decide))).trans a.ht, (fr _ (keep _ (by decide))).trans a.denom,
    (fr _ (keep _ (by decide))).trans a.goal, (fr _ (keep _ (by decide))).trans a.wire⟩

theorem load_ok (b : Room w N h p) (a : Args m N h tape p) :
    Pilot.B.DrawBlock w loadOps m prepareWrites
      (fun v => Copied v N h tape p ∧ v 20 = (h : ℤ)) := by
  have high := b.high
  have hn : addressBits N ≤ (w.env 0).width := b.dim
  have hh : addressBits h ≤ (w.env 0).width := (Setup.size_self h).trans (by have := b.wide; omega)
  have hp : addressBits p ≤ (w.env 0).width := data_word (z := (p : ℤ)) b.ptr
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  constructor
  · simp [loadOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, a.dim, a.ht, a.header, hn, hh, hp, zero]
    omega
  · simp [loadOps, writesIn, Named.Op.lower, Op.writeAddress, prepareWrites, Setup.loopWrites]
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp [loadOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.dim, a.ht, a.ptr, a.header, a.denom]

def controlWrites : Finset ℕ := {22, 241, 242, 218}

structure Control (m : Memory) (h : ℕ) : Prop where
  level : m 241 = ((h-1 : ℕ) : ℤ)
  scale : m 242 = ((2^(h-1) : ℕ) : ℤ)
  rounds : m 218 = (Vote.repetitions (Signed.precision h) : ℤ)

theorem control_ok (b : Room w N h p) (pos : 0 < h) (a : Copied m N h tape p)
    (count : m 21 = (h.size : ℤ)) :
    Pilot.B.DrawBlock w controlOps m controlWrites (fun v => Control v h) := by
  have high := b.high
  have wide := b.wide
  have hh : addressBits h ≤ (w.env 0).width := (Setup.size_self h).trans (by omega)
  have hs : addressBits h.size ≤ (w.env 0).width := (Setup.size_self _).trans hh
  have hd : bits ((2 : ℤ)^(h+3)) ≤ (w.env 0).width := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_pow, Setup.bits_nat, Nat.size_pow]
    omega
  have sum : bits ((h.size : ℤ) + 12) ≤ (w.env 0).width := by
    have le : (h.size+12).size ≤ (w.env 0).width :=
      (Setup.size_self _).trans (by have := Setup.size_self h; omega)
    simpa using (show bits (((h.size+12 : ℕ) : ℤ)) ≤ (w.env 0).width from le)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have twelve : bits (12 : ℤ) ≤ (w.env 0).width := address_word (i := 12) (by omega)
  have sixteen : bits (16 : ℤ) ≤ (w.env 0).width := address_word (i := 16) (by omega)
  constructor
  · simp [controlOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, a.ht, a.denom, count, hh, hs, hd, sum,
      one, twelve, sixteen]
    omega
  · simp [controlOps, writesIn, Named.Op.lower, Op.writeAddress, controlWrites]
  · have scale := divide_denom pos
    have rounds := vote_count pos
    simp only [Nat.cast_pow, Nat.cast_ofNat] at scale
    constructor <;> simp [controlOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.ht, a.denom, count, scale, rounds, Nat.cast_sub pos]

theorem clear_ok (b : Room w N h p) (pos : 0 < h) (a : Copied m N h tape p)
    (c : Control m h) :
    Pilot.B.DrawBlock w clearOps m prepareWrites (fun v => Staged v N h tape p) := by
  have high := b.high
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  constructor
  · simp [clearOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, operands,
      memoryAddresses, zero]
    omega
  · simp [clearOps, writesIn, Named.Op.lower, Op.writeAddress, prepareWrites]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_4 =>
      rw [initial_eq pos]
      constructor <;> simp [clearOps, evalBlock, Named.Op.lower, Op.eval,
        Finsupp.update_apply, a.ht, a.goal, c.level, c.scale, WalkState.State.start,
        WalkState.rhs, WalkState.bestWord, WalkState.Phase.code, Verdict.word]
    all_goals simp [clearOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.args.base, a.args.side, a.args.height, c.rounds, a.wire]

private theorem preserve_counter (a : Copied m N h tape p)
    (fr : SameOutside Setup.loopWrites m u) : Copied u N h tape p := by
  apply a.frame fr
  simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem preserve_control (a : Copied m N h tape p)
    (fr : SameOutside controlWrites m u) : Copied u N h tape p := by
  apply a.frame fr
  simp only [controlWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem prepare_exact (b : Room w N h p) (pos : 0 < h) (a : Args m N h tape p) :
    Exact w prepare m (prepareTicks h) prepareWrites (fun v => Staged v N h tape p) := by
  have high := b.high
  have wide := b.wide
  apply (Exact.block (load_ok b a)).seq
  rintro v _ ⟨copied, count⟩
  have len := size_exact (w := w) (by omega) (by omega)
    ((Setup.size_self h).trans (by omega)) count
  apply (len.mono (D := prepareWrites) Finset.subset_union_left
    (next := fun v => Copied v N h tape p ∧ v 21 = (h.size : ℤ))
    (fun _ fr n => ⟨preserve_counter copied fr, n⟩)).seq
  rintro z _ ⟨kept, n⟩
  have ctl := Exact.block (control_ok b pos kept n)
  apply (ctl.mono (D := prepareWrites) (by decide)
    (next := fun v => Copied v N h tape p ∧ Control v h)
    (fun _ fr c => ⟨preserve_control kept fr, c⟩)).seq
  exact fun _ _ pair => Exact.block (clear_ok b pos pair.1 pair.2)

/-- Library certificate by direct composition with the bounded size counter. -/
theorem prepare_runs (b : Room w N h p) (pos : 0 < h) (a : Args m N h tape p) :
    Runs w prepare m (prepareTicks h) prepareWrites (fun v => Staged v N h tape p) := by
  have high := b.high
  have wide := b.wide
  apply (load_ok b a).runs.seq_same
  rintro v _ ⟨copied, count⟩
  have len := Setup.size_run (W := w) (by omega) (by omega)
    ((Setup.size_self h).trans (by omega)) count
  apply (len.mono (F := prepareWrites) Finset.subset_union_left le_rfl
    (next := fun v => Copied v N h tape p ∧ v 21 = (h.size : ℤ))
    (fun _ fr n => ⟨preserve_counter copied fr, n⟩)).seq_same
  rintro z _ ⟨kept, n⟩
  apply ((control_ok b pos kept n).runs.mono (F := prepareWrites) (by decide) le_rfl
    (next := fun v => Copied v N h tape p ∧ Control v h)
    (fun _ fr c => ⟨preserve_control kept fr, c⟩)).seq_same
  exact fun _ _ pair => (clear_ok b pos pair.1 pair.2).runs

#print axioms prepare_exact
#print axioms prepare_runs

end CVPRelease.WalkInit
