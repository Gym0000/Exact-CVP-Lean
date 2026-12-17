import ExactCVP.ReleaseRectKeepSlack

/-!
# Linear wrapper cost and one charged stochastic stage

The original solver bill is used at PC+200 and frontier F+66. No
per-tile charge is added for saving or reloading. The extra term uses
only the bit lengths of the spill address and the largest signed bank
word. The setup bound already covers the third index even at zero stride.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

def overhead (w A B : ℕ) := 216 + 5*A + B + 2*(66*(56 + 2*A + w))

def extra (w A : ℕ) := 7608 + 269*A + 132*w

theorem overhead_eq (w A B : ℕ) : overhead w A B = extra w A + B := by
  unfold overhead extra
  omega

def bill (plan : Schedule) (K : ℕ) (Z : Program) (pc : ℕ) (p : Bank)
    (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (w : ℕ) :=
  RectSetup.limit plan K Z (pc+200) (shifted p) C D R h + extra w p.free.size

theorem report_le (space : Space p n a b c d q)
    (r : RectSetup.Result Z (shifted p) C D R h t x) :
    reportBits x.state.mem ≤ 1 + 2*p.free.size + c.size := by
  have flag : bits (x.state.mem 141) ≤ 1 := by
    rcases r.flag with ⟨off,_⟩ | ⟨on,_⟩
    · rw [off]
      decide
    · rw [on]
      decide
  have ax := space.mid.bound
  have by' := space.diff.bound
  have hx : x.value.1.1.val < a := x.value.1.1.isLt
  have hy : x.value.1.2.1.val < b := x.value.1.2.1.isLt
  have left := Nat.size_le_size (show x.value.1.1.val ≤ p.free by omega)
  have right := Nat.size_le_size (show x.value.1.2.1.val ≤ p.free by omega)
  have other := Nat.size_le_size x.value.1.2.2.isLt.le
  rw [reportBits, r.selected.x, r.selected.y, r.selected.z]
  change bits (x.state.mem 141) + x.value.1.1.val.size + x.value.1.2.1.val.size +
    x.value.1.2.2.val.size ≤ _
  omega

theorem overhead_le (entry : Entry H p C D R h s t)
    (r : RectSetup.Result Z (shifted p) C D R h t x) :
    Clear.blockCharge enterOps s.mem + Clear.blockCharge leaveOps x.state.mem ≤
      overhead (width s.mem) p.free.size c.size := by
  have hi := entry.input.space.high
  have addr : (p.free+66).size ≤ p.free.size+1 := by
    have bound := WalkFinish.sum_size p.free 66
    have small := Nat.size_le_size (show 66 ≤ p.free by omega)
    omega
  have words := report_le entry.input.space r
  have cost := transfer_le hi s.mem
  rw [enter_cost entry.input, leave_cost hi r.header.dst (entry.retained r), overhead]
  omega

theorem bill_mono {w w' : ℕ} (le : w ≤ w') :
    bill plan K Z s.pc p C D R h w ≤ bill plan K Z s.pc p C D R h w' := by
  unfold bill extra
  omega

/-- In positive rank or dimension all index addresses fit at the original
heap frontier. At zero stride the bound on the third count remains explicit. -/
theorem ordinary (space : Space p n a b c d q) (pos : 0 < n ∨ 0 < d) (w : ℕ) :
    overhead w p.free.size c.size ≤ overhead w p.free.size p.free.size := by
  have le : c ≤ p.free := by
    rcases pos with hn | hd
    · exact (Nat.le_mul_of_pos_right c hn).trans
        ((Nat.le_add_left ..).trans space.other.bound)
    · exact (Nat.le_mul_of_pos_right c hd).trans
        ((Nat.le_add_left ..).trans space.z.bound)
  have := Nat.size_le_size le
  unfold overhead
  omega

/-- A single bound pays both fuel and machine time, with one spare halt tick. -/
theorem Complete.charge (e : Complete H Z T plan K p C D R h s ν) :
    let cap := bill plan K Z s.pc p C D R h (width s.mem)
    ticks plan K p n a b c d (rowWidth C R h) s.pc Z.length + 1 ≤ cap ∧
    ∀ y ∈ ν.support, y.state.time + 1 ≤ s.time + cap := by
  obtain ⟨t, μ, f, entry, body, last, rfl⟩ := e.traced
  obtain ⟨fuel, time⟩ := body.charge
  rw [entry.path.pc] at fuel time
  have enough : 407 ≤ extra (width s.mem) p.free.size := by unfold extra; omega
  simp only [bill, RectSetup.limit, ticks]
  constructor
  · omega
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have guest := guest_slack body x hx
  rw [entry.path.pc, entry.path.clock] at guest
  have price := overhead_le entry (body.result x hx)
  rw [overhead_eq] at price
  change (f x).time + 1 ≤ _
  rw [(last x hx).path.clock]
  omega

theorem Complete.paid (e : Complete H Z T plan K p C D R h s ν) (well : WellFormed s)
    (y) (hy : y ∈ ν.support) :
    y.ticks + 1 ≤ bill plan K Z s.pc p C D R h (width s.mem) ∧
    y.state.time + 1 ≤ s.time + bill plan K Z s.pc p C D R h (width s.mem) ∧
    y.state.peak ≤ s.peak + 2*(y.state.time-s.time) :=
  ⟨(Nat.succ_le_succ (e.physical.bounded y hy)).trans e.charge.1, e.charge.2 y hy,
    peak_le_initial_plus_twice_elapsed H _ s _ well (e.physical.physical y hy)⟩

theorem Complete.stage (e : Complete H Z T plan K p C D R h s ν) :
    FlagImage.Stage H s (bill plan K Z s.pc p C D R h (width s.mem))
      (law Z T C R h) (Result Z p C D R h s) ν :=
  ⟨e.physical.weaken (Nat.le_of_succ_le e.charge.1), e.joint,
    fun y hy => ⟨e.result y hy, Nat.le_of_succ_le (e.charge.2 y hy)⟩⟩

theorem Complete.stage_of_width (e : Complete H Z T plan K p C D R h s ν)
    {w : ℕ} (wide : ∀ j, 134 ≤ j → j < 200 → bits (s.mem j) ≤ w) :
    FlagImage.Stage H s (bill plan K Z s.pc p C D R h w)
      (law Z T C R h) (Result Z p C D R h s) ν := by
  have le : bill plan K Z s.pc p C D R h (width s.mem) ≤ bill plan K Z s.pc p C D R h w :=
    bill_mono (width_iff.mpr wide)
  refine ⟨e.stage.segment.weaken le, e.joint, ?_⟩
  intro y hy
  exact ⟨e.result y hy, (e.stage.post y hy).2.trans (Nat.add_le_add_left le _)⟩

#print axioms overhead
#print axioms extra
#print axioms overhead_le
#print axioms ordinary
#print axioms Complete.charge
#print axioms Complete.paid
#print axioms Complete.stage
#print axioms Complete.stage_of_width

end CVPRelease.RectKeep

