import ExactCVP.ReleaseShiftBlockPadding

/-! # Denominator, vote count and the complete setup suffix -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m : Memory} {w N h x : ℕ}

def exponentOps : Ops := [.const r[23] 3, .add r[20] r[240] r[23]]
def denomText : Text := .seq (block exponentOps) (powTo r[214])
def denomWrites : Finset ℕ := insert 214 Edge.controlWrites
def denomTicks (h : ℕ) : ℕ := 2 + powCost (h + 3)

theorem denom_run (b : Budget W w N) (hval : m 240 = (h : ℤ)) (small : h ≤ edgeWidth w N) :
    Checked W denomText m (denomTicks h) denomWrites
      (fun u => u 214 = ((2^(h+3) : ℕ) : ℤ)) := by
  have room := b.room
  have fit := b.spare
  have wh := b.word small
  have three : bits (3 : ℤ) ≤ (W.env 0).width := b.large
  have exp : Checked W (block exponentOps) m 2 denomWrites (fun u => u 20 = ((h+3 : ℕ) : ℤ)) := by
    refine Checked.block exponentOps ?_ ?_ ?_
    · simp [exponentOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
        memoryAddresses, Finsupp.update_apply, hval, three, wh]
      omega
    · simp [exponentOps, writesIn, Named.Op.lower, Op.writeAddress, denomWrites,
        Edge.mem_controlWrites]
    · simp [exponentOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hval]
  refine exp.seq_same ?_
  intro u _ v
  have sub : insert 214 Setup.loopWrites ⊆ denomWrites := by decide
  exact weaken sub (powTo_run r[214] b v (by omega))

def voteOps : Ops :=
  [.const r[23] 12, .add r[23] r[21] r[23], .const r[22] 16, .mul r[218] r[22] r[23]]

def voteText : Text := .seq (sizeFrom r[240]) (block voteOps)
def voteWrites : Finset ℕ := insert 218 Edge.controlWrites
def voteTicks (h : ℕ) : ℕ := sizeCost h + 4

theorem vote_run (b : Budget W w N) (hval : m 240 = (h : ℤ))
    (pos : 0 < h) (small : h ≤ edgeWidth w N) :
    Checked W voteText m (voteTicks h) voteWrites
      (fun u => u 218 = (Vote.repetitions (Signed.precision h) : ℤ)) := by
  have room := b.room
  have fit := b.spare
  have wh := b.word small
  have whs := b.word ((Setup.size_self _).trans small)
  have twelve : bits (12 : ℤ) ≤ (W.env 0).width :=
    (show bits (12 : ℤ) ≤ 10 by decide).trans b.basic
  have sixteen : bits (16 : ℤ) ≤ (W.env 0).width :=
    (show bits (16 : ℤ) ≤ 10 by decide).trans b.basic
  have plus := (counter_bits small).2.2.1
  have sub : Setup.loopWrites ⊆ voteWrites := by decide
  refine (weaken sub (sizeFrom_run (s := r[240]) b (by decide) hval wh)).seq_same ?_
  intro u _ v
  refine Checked.block voteOps ?_ ?_ ?_
  · simp [voteOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, v, whs, twelve, sixteen]
    omega
  · simp [voteOps, writesIn, Named.Op.lower, Op.writeAddress, voteWrites, Edge.mem_controlWrites]
  · simp [voteOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, v, reps_eq pos]

def setupText : Text := .seq heightText (.seq padText (.seq denomText voteText))
def setupWrites : Finset ℕ := heightWrites ∪ (padWrites ∪ (denomWrites ∪ voteWrites))

theorem mem_setupWrites {i : ℕ} :
    i ∈ setupWrites ↔ (20 ≤ i ∧ i < 30) ∨ i = 256 ∨ i = 211 ∨ i = 214 ∨
      i = 218 ∨ i = 240 ∨ i = 249 := by
  simp only [setupWrites, heightWrites, padWrites, denomWrites, voteWrites, Finset.mem_union,
    Finset.mem_insert, Edge.mem_controlWrites]
  tauto

def setupTicks (N x : ℕ) : ℕ :=
  let h := x.log2 + 1
  heightTicks x + (padTicks N h + (denomTicks h + voteTicks h))

structure Outputs (N h : ℕ) (m : Memory) : Prop where
  height : m 240 = (h : ℤ)
  side : m 211 = (padSize N h : ℤ)
  denom : m 214 = ((2^(h+3) : ℕ) : ℤ)
  mult : m 249 = (Walk.multiplierBits N h : ℤ)
  reps : m 218 = (Vote.repetitions (Signed.precision h) : ℤ)

theorem setup_checked (b : Budget W w N) (nval : m 210 = (N : ℤ))
    (peak : m 35 = (x : ℤ)) (small : x.size ≤ edgeWidth w N) :
    Checked W setupText m (setupTicks N x) setupWrites (Outputs N (x.log2+1)) := by
  have hs := height_le small
  refine (height_run b peak small).seq ?_
  intro s fr h
  refine (pad_run b ((fr 210 (by decide)).trans nval) h hs).seq ?_
  rintro t ft ⟨side,mult⟩
  have h' := (ft 240 (by decide)).trans h
  refine (denom_run b h' hs).seq ?_
  intro u fu denom
  have h'' := (fu 240 (by decide)).trans h'
  apply (vote_run b h'' (Nat.succ_pos _) hs).result
  intro v fv reps
  exact ⟨(fv 240 (by decide)).trans h'',
    (fv 211 (by decide)).trans ((fu 211 (by decide)).trans side),
    (fv 214 (by decide)).trans denom,
    (fv 249 (by decide)).trans ((fu 249 (by decide)).trans mult), reps⟩

/-- The entire scalar suffix needs just the dimension and maximum. -/
theorem setup_run (b : Budget W w N) (nval : m 210 = (N : ℤ))
    (peak : m 35 = (x : ℤ)) (small : x.size ≤ edgeWidth w N) :
    Runs W setupText m (setupTicks N x) setupWrites (Outputs N (x.log2+1)) :=
  (setup_checked b nval peak small).runs

theorem setup_rate (small : x.size ≤ edgeWidth w N) :
    setupTicks N x ≤ 33 * edgeWidth w N + 90 := by
  have h := height_le small
  have j := padArg_size h
  have k := (Setup.size_self _).trans h
  unfold setupTicks heightTicks sizeCost padTicks denomTicks voteTicks sizeCost powCost
  simp only
  omega

#print axioms setupText
#print axioms setup_run
#print axioms setup_rate

end CVPRelease.ShiftBlock
