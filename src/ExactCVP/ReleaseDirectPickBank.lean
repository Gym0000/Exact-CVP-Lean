import ExactCVP.ReleaseDirectPickPlaced

/-! # Register preservation inside the upstream list postprocessor -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open CleanSetup (Descriptor)
open Split (IntTable)

variable {m n u w L j k : ℕ} {W : Window} {D : Descriptor}
  {B : Represent.Bases} {c : TrimRAM.Params} {X : IntTable m n} {V : Fin m → ℤ}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)} {P : Program} {s z : State}

/-- The original instance descriptor and the caller's bank. -/
def Saved (i : ℕ) := (120 ≤ i ∧ i ≤ 123) ∨ (140 ≤ i ∧ i ≤ 199)

def Bank (s z : Memory) := ∀ i, Saved i → z i = s i

theorem Bank.trans {a b c : Memory} (h : Bank a b) (g : Bank b c) : Bank a c :=
  fun i hi => (g i hi).trans (h i hi)

theorem represent_away (l : Represent.Layout W B xs.length m n)
    (hs : Fits w (ScoreRAM.scores X V xs.get)) (lo : 120 ≤ j) (hi : j ≤ 199) :
    j ∉ Represent.writes B X V xs := by
  have buffers : j ∉ WinnerRAM.buffers B.work xs.length (2^n) :=
    fun h => by have := l.parity.win.high h; omega
  have parity : j ∉ ParityKeys.capacity B.work xs.length n := by
    have := l.parity.win.keys.high
    simp only [ParityKeys.capacity,Finset.mem_union,ParityKeys.mem_packWrites,
      WinnerRAM.capacity,WinnerRAM.mem_regs,Finset.mem_insert,buffers,or_false]
    omega
  have pk : j ∉ ParityKeys.writes B.work xs (ScoreRAM.scores X V xs.get) :=
    fun h => parity (ParityKeys.writes_sub hs h)
  have := l.score.outHigh
  have := l.dest.high
  simp only [Represent.writes,Represent.selectWrites,Represent.copyWrites,Finset.mem_union,
    ScoreRAM.mem_tableWrites,Represent.parityRegs,Finset.mem_insert,Finset.mem_singleton,
    Represent.mem_gatherRegs,DistinctRows.mem_gatherWrites,pk,or_false]
  omega

theorem trim_away {dst r : ℕ} {f : Fin k → ℤ} (l : CleanJoint.Layout W B c dst u m n)
    (lo : 120 ≤ j) (hi : j ≤ 199) :
    j ∉ CleanJoint.later c dst r f n := by
  have := l.split.scoreHigh
  have := l.split.idsHigh
  have := l.split.dstHigh
  simp only [CleanJoint.later,CleanJoint.gatherWrites,CleanJoint.finishWrites,
    CleanJoint.scoreRegs,CleanJoint.trimRegs,TrimRAM.footprint,TrimRAM.writes,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,DistinctRows.mem_gatherWrites,
    TrimRAM.mem_indexWrites,TrimRAM.mem_gatherWrites]
  omega

theorem init_away (hj : Saved j) : j ∉ CleanSetup.limitRegs ∪ CleanSetup.setupRegs := by
  unfold Saved at hj
  simp only [CleanSetup.limitRegs,CleanSetup.setupRegs,CleanSetup.loadRegs,Setup.loopWrites,
    CleanSetup.scalarRegs,CleanSetup.indexRegs,CleanSetup.tailRegs,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,mem_rg]
  omega

theorem clean_bank (p : CleanSetup.Placed L D A t X V xs P s z k)
    (hj : j ≤ k) {b : State} (hb : b ∈ (run P j s).support) : Bank s.mem b.mem := by
  let d := CleanSetup.limited D xs.length
  let win := CleanSetup.arena D xs.length m n s.mem
  have l := p.high.limitedHigh.layout (W:=win) le_rfl
  have hs := p.input.fits.scores (CleanJoint.score_width (W:=win)
    (c:=CleanSetup.params d xs.length n) CleanSetup.width_joint)
  intro i hi
  have range : 120 ≤ i ∧ i ≤ 199 := by unfold Saved at hi; omega
  apply p.phase.path.prefixFrame j hj b hb
  rw [CleanSetup.writes,CleanSetup.exactWrites,CleanJoint.writes_eq,
    ← Finset.union_assoc,Finset.mem_union]
  refine not_or.mpr ⟨init_away hi,?_⟩
  rw [Finset.mem_union]
  exact not_or.mpr ⟨represent_away l.original hs range.1 range.2,
    trim_away l range.1 range.2⟩

#print axioms represent_away
#print axioms trim_away
#print axioms clean_bank

end CVPRelease.DirectPick
