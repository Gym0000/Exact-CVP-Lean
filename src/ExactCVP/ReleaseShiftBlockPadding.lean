import ExactCVP.ReleaseShiftBlockHeight

/-!
# Power-of-two padding and multiplier length

Count the binary digits of max(2,N,h) minus one. Use this same count
both for the power loop and for the multiplier bit length.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m : Memory} {w N h : ℕ}

def minusOne : Ops := [.const r[23] 1, .sub r[20] r[24] r[23]]

def argText : Text :=
  .seq (.atom (.const r[24] 2)) (.seq (maxText r[24] r[210])
    (.seq (maxText r[24] r[240]) (block minusOne)))

theorem arg_run (b : Budget W w N) (nval : m 210 = (N : ℤ))
    (hval : m 240 = (h : ℤ)) (small : h ≤ edgeWidth w N) :
    Checked W argText m (1 + (9 + (9 + 2))) Edge.controlWrites
      (fun u => u 20 = (padArg N h : ℤ)) := by
  have room := b.room
  have fit := b.spare
  have start : Checked W (.atom (.const r[24] 2)) m 1 Edge.controlWrites
      (fun s => s 24 = (↑(2 : ℕ) : ℤ)) := by
    apply Checked.atom
    · simp [Named.Op.lower]
    · have w2 : bits (2 : ℤ) ≤ (W.env 0).width := b.large
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, w2]
      omega
    · exact show 24 ∈ Edge.controlWrites by decide
    · simp [Named.Op.lower, Op.eval]
  refine start.seq_same (j := 9+(9+2)) ?_
  intro s fr c
  have two : (2 : ℕ).size ≤ edgeWidth w N := by change 2 ≤ _; unfold edgeWidth; omega
  have wn : N.size ≤ edgeWidth w N := by have := dim_size N; unfold edgeWidth; omega
  have wh := (Setup.size_self _).trans small
  have first := maxNat_run (r := r[24]) (s := r[210]) b (by decide) c
    ((fr 210 (by decide)).trans nval) two wn
  have sub : cmpWrites r[24] ⊆ Edge.controlWrites := by decide
  refine (weaken sub first).seq_same (j := 9+2) ?_
  intro t ft v
  have second := maxNat_run (r := r[24]) (s := r[240]) b (by decide) v
    (((fr.trans ft) 240 (by decide)).trans hval) (max_size two wn) wh
  rw [max_assoc] at second
  refine (weaken sub second).seq_same (j := 2) ?_
  intro u _ e
  change u 24 = ((max 2 (max N h) : ℕ) : ℤ) at e
  have value : bits (u 24) ≤ (W.env 0).width := by
    rw [e]
    exact (max_size two (max_size wn wh)).trans (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ 2 by decide).trans b.large
  refine Checked.block minusOne ?_ ?_ ?_
  · simp [minusOne, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, one, value]
    omega
  · simp [minusOne, writesIn, Named.Op.lower, Op.writeAddress, Edge.mem_controlWrites]
  · rw [padArg, Nat.cast_sub (by omega)]
    simp [minusOne, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, e]

/-- Multiply the digit count by ten, add the denominator exponent and
copy the unmodified digit count into the doubling counter. -/
def multiOps : Ops :=
  [.const r[23] 10, .mul r[249] r[21] r[23], .const r[23] 3, .add r[23] r[240] r[23],
   .add r[249] r[249] r[23], .const r[23] 0, .add r[20] r[21] r[23]]

def padWrites : Finset ℕ := insert 211 (insert 249 Edge.controlWrites)

theorem multi_run (b : Budget W w N) (hval : m 240 = (h : ℤ)) (small : h ≤ edgeWidth w N)
    (e : m 21 = ((padArg N h).size : ℤ)) :
    Checked W (block multiOps) m 7 padWrites (fun u =>
      u 249 = (Walk.multiplierBits N h : ℤ) ∧ u 20 = ((padArg N h).size : ℤ)) := by
  have room := b.room
  have fit := b.spare
  have wh := b.word small
  have wj := b.word (padArg_size small)
  have ten : bits (10 : ℤ) ≤ (W.env 0).width := (show bits (10 : ℤ) ≤ 10 by decide).trans b.basic
  have three : bits (3 : ℤ) ≤ (W.env 0).width := b.large
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  obtain ⟨exp, prod, _⟩ := counter_bits small
  refine Checked.block multiOps ?_ ?_ ?_
  · simp [multiOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, hval, e, wh, wj, ten, three, zero]
    omega
  · simp [multiOps, writesIn, Named.Op.lower, Op.writeAddress, padWrites, Edge.mem_controlWrites]
  · simp [multiOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, e, hval, mult_eq]

def padText : Text :=
  .seq argText (.seq Setup.sizeText (.seq (block multiOps) (powTo r[211])))

def padTicks (N h : ℕ) : ℕ :=
  let j := (padArg N h).size
  (1 + (9 + (9 + 2))) + ((1 + (j * 7 + 3)) + (7 + powCost j))

theorem pad_run (b : Budget W w N) (nval : m 210 = (N : ℤ))
    (hval : m 240 = (h : ℤ)) (small : h ≤ edgeWidth w N) :
    Checked W padText m (padTicks N h) padWrites
      (fun u => u 211 = (padSize N h : ℤ) ∧ u 249 = (Walk.multiplierBits N h : ℤ)) := by
  have fit := b.spare
  have arg := arg_run b nval hval small
  have sub : Edge.controlWrites ⊆ padWrites := by decide
  refine (weaken sub arg).seq_same ?_
  intro s fr v
  have wj := padArg_size small
  have size := size_checked b.room b.large (wj.trans (by omega)) v
  have sub' : Setup.loopWrites ⊆ padWrites := by decide
  refine (weaken sub' size).seq_same ?_
  intro t ft e
  have mul := multi_run b (((fr.trans ft) 240 (by decide)).trans hval) small e
  refine mul.seq_same ?_
  rintro u _ ⟨val,c⟩
  have power := powTo_run r[211] b c (by omega)
  apply power.mono (by decide) le_rfl
  intro z keep out
  rw [pad_eq]
  exact ⟨out,(keep 249 (by decide)).trans val⟩

#print axioms padText
#print axioms pad_run

end CVPRelease.ShiftBlock
