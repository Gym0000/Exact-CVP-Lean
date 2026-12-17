import ExactCVP.ReleaseWalkInitPrepare

/-! # The resident frame and the only instruction after the draw -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {m u : Memory} {N h tape p F base dst : ℕ} {x : Block N} {w : Window}

/-- The complete register footprint plus the exact half-open interval. -/
theorem mem_writes {i : ℕ} :
    i ∈ writes tape N h ↔
      (20 ≤ i ∧ i ≤ 24) ∨ (201 ≤ i ∧ i ≤ 203) ∨ i = 206 ∨ i = 208 ∨ i = 215 ∨
      i = 218 ∨ i = 219 ∨ (241 ≤ i ∧ i ≤ 249) ∨ i = 255 ∨ i = 256 ∨
      (tape ≤ i ∧ i < tape + Walk.multiplierBits N h) := by
  simp only [writes, prepareWrites, Setup.loopWrites, TapeRAM.multiplierWrites,
    TapeRAM.widthWrites, TapeRAM.numberWrites, TapeRAM.descriptors, Draw.writes,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

theorem high_frame (fr : SameOutside (writes tape N h) m u) {i : ℕ} (high : 258 ≤ i)
    (outside : i < tape ∨ tape + Walk.multiplierBits N h ≤ i) : u i = m i :=
  fr i (by rw [mem_writes]; omega)

/-- Pointwise preservation applies in either layout order, including
touching endpoints. No assumption bounds the encoded words. -/
theorem Input.square (a : Input m x base dst tape p F)
    (fr : SameOutside (writes tape N (height x)) m u)
    {i : ℕ} (lo : base ≤ i) (hi : i < base + 3 * (N*N)) : u i = m i := by
  have gap := a.separate
  unfold apart at gap
  exact high_frame fr (a.dataHigh.trans lo) (by omega)

theorem Input.encoded_frame (a : Input m x base dst tape p F)
    (fr : SameOutside (writes tape N (height x)) m u) : BlockABI.Encoded u base x := by
  refine ⟨fun i j => (a.square fr ?_ ?_).trans (a.encoded.1 i j),
    fun i j => (a.square fr ?_ ?_).trans (a.encoded.2.1 i j),
    fun i j => (a.square fr ?_ ?_).trans (a.encoded.2.2 i j)⟩
  all_goals have := CVPRelease.Edge.flat_bound i j; omega

/-- The entire caller input, including 204 and 220 and every clean cell,
is invariant even in the middle of the tape writer. -/
theorem Input.frame (a : Input m x base dst tape p F)
    (fr : SameOutside (writes tape N (height x)) m u) : Input u x base dst tape p F := by
  have high := a.tapeHigh
  have fits := a.fits
  have keep (i : ℕ) (hi : i = 200 ∨ i = 204 ∨ (210 ≤ i ∧ i ≤ 214) ∨ i = 220 ∨ i = 240) :
      u i = m i := fr i (by rw [mem_writes]; omega)
  refine ⟨⟨(keep _ (by decide)).trans a.dim, (keep _ (by decide)).trans a.ht,
    (keep _ (by decide)).trans a.denom, (keep _ (by decide)).trans a.ptr,
    (keep _ (by decide)).trans a.header⟩, (keep _ (by decide)).trans a.side,
    (keep _ (by decide)).trans a.source, (keep _ (by decide)).trans a.fields,
    (keep _ (by decide)).trans a.bank, a.encoded_frame fr, ?_, a.dataHigh, high, fits, a.separate⟩
  exact fun i hi => (high_frame fr (by omega) (Or.inr (fits.trans hi))).trans (a.clean i hi)

theorem Staged.frame (a : Staged m N h tape p) (high : 258 ≤ tape)
    (fr : SameOutside (TapeRAM.multiplierWrites tape N h ∪ {215}) m u) :
    Staged u N h tape p := by
  have keep (i : ℕ) (hi : i = 200 ∨ i = 202 ∨ i = 203 ∨ (218 ≤ i ∧ i ≤ 255)) :
      u i = m i := by
    apply fr
    simp only [TapeRAM.multiplierWrites, TapeRAM.widthWrites, TapeRAM.numberWrites,
      TapeRAM.descriptors, Draw.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_rg]
    omega
  have c := a.cursor
  exact ⟨⟨(keep _ (by decide)).trans a.args.base, (keep _ (by decide)).trans a.args.side,
    (keep _ (by decide)).trans a.args.height⟩,
    ⟨(keep _ (by decide)).trans c.height, (keep _ (by decide)).trans c.level,
     (keep _ (by decide)).trans c.scale, (keep _ (by decide)).trans c.goal,
     (keep _ (by decide)).trans c.test, (keep _ (by decide)).trans c.old,
     (keep _ (by decide)).trans c.child, (keep _ (by decide)).trans c.index,
     (keep _ (by decide)).trans c.seen, (keep _ (by decide)).trans c.best,
     (keep _ (by decide)).trans c.phase⟩,
    (keep _ (by decide)).trans a.rounds, (keep _ (by decide)).trans a.wire⟩

theorem Staged.zero (a : Staged m N h tape p) (pos : 0 < h) : m 243 = 0 := by
  rw [a.cursor.goal, initial_eq pos]
  rfl

/-- Copy the sampled word with the actual zero in 243. The old contents
of 215 play no part in the instruction's operands or charge. -/
theorem save_ok (b : Room w N h p) (pos : 0 < h) (a : Staged m N h tape p)
    (r : TapeRAM.Ticket (Walk.multiplierBits N h)) (sample : m 20 = (r.val : ℤ)) :
    Pilot.B.DrawBlock w saveOps m {215} (fun v => v 215 = (r.val : ℤ)) := by
  have high := b.high
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have wide : addressBits r.val ≤ (w.env 0).width :=
    data_word (z := (r.val : ℤ)) ((Nat.size_le.mpr r.isLt).trans b.draw)
  constructor
  · simp [saveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses,
      a.zero pos, sample, wide, zero]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [saveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, sample, a.zero pos]

theorem save_runs (b : Room w N h p) (pos : 0 < h) (a : Staged m N h tape p)
    (r : TapeRAM.Ticket (Walk.multiplierBits N h)) (sample : m 20 = (r.val : ℤ)) :
    Runs w (block saveOps) m 1 {215} (fun v => v 215 = (r.val : ℤ)) :=
  (save_ok b pos a r sample).runs

/-- In addition to the sampled register, the exact tape which encodes
it and all of the tape descriptors remain resident. -/
structure Saved (m : Memory) (N h tape p : ℕ)
    (r : TapeRAM.Ticket (Walk.multiplierBits N h)) : Prop extends Staged m N h tape p where
  word : m 215 = (r.val : ℤ)
  packed : m 20 = (r.val : ℤ)
  prepared : TapeRAM.Prepared m tape (Walk.multiplierBits N h)
  resident : ∀ t, Draw.ticket t = r → TapeRAM.Resident m tape t

/-- The memory contract used at the first node. -/
structure Post (m : Memory) (x : Block N) (base dst tape p F : ℕ)
    (r : TapeRAM.Ticket (Walk.multiplierBits N (height x))) : Prop
    extends Saved m N (height x) tape p r where
  input : Input m x base dst tape p F
  fixed : WalkState.Fixed m N (padSize N (height x)) base dst (height x) r.val

theorem Saved.post {r : TapeRAM.Ticket (Walk.multiplierBits N (height x))}
    (saved : Saved u N (height x) tape p r) (a : Input m x base dst tape p F)
    (fr : SameOutside (writes tape N (height x)) m u) :
    Post u x base dst tape p F r := by
  have b := a.frame fr
  exact ⟨saved, b, b.dim, b.side, b.source, b.fields, b.denom, saved.word⟩

#print axioms mem_writes
#print axioms Input.frame
#print axioms save_runs
#print axioms Saved.post

end CVPRelease.WalkInit
