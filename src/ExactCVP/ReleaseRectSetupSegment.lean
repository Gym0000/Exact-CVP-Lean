import ExactCVP.ReleaseRectSetupPlaced

/-! # One placed segment from the raw state through search and decoding -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open CVP.Parameters (Schedule Fits)
open CVPRelease.Flow
open RecoverRows (Answer)
open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ} {ν : PMF (Exit (Answer a b c n))}

def totalTicks (plan : Schedule) (K : ℕ) (p : Bank) (n a b c d v pc len : ℕ) :=
  ticks n + RecoverRows.totalTicks plan K v n d (sizeBound p n a b c d) (pc+38) len a b c

def totalTime (plan : Schedule) (K : ℕ) (p : Bank) (n a b c d q v w pc : ℕ) (Z : Program) :=
  fee p n a b c d pc + RecoverRows.totalTime plan K v n d (sizeBound p n a b c d)
    (pc+38) Z a b c (p.search n) q w

/-- Only the middle search term is multiplied by the number of tiles. -/
def bill (plan : Schedule) (K : ℕ) (p : Bank) (n a b c d q v w pc : ℕ) (Z : Program) :=
  let k := (Split.schedule a b c (2^exponent n)).length
  let A := (p.free+n).size + q.size + c.size + (RecoverRows.entry (pc+38) Z).size + 7
  fee p n a b c d pc +
    (Rectangle.factor K v n d (sizeBound p n a b c d) (pc+38) Z * (Meter.tile plan n * k) +
      RecoverRows.overhead w A n)

private theorem combine {i j cost fuel time rest : ℕ}
    (setup : i ≤ cost) (cash : j ≤ cost) (tail : fuel + 1 ≤ rest ∧ time + 1 ≤ rest) :
    i + fuel + 1 ≤ cost + rest ∧ j + time + 1 ≤ cost + rest := by
  omega

theorem Return.charge (e : Return H p C D R h s t) (plan : Schedule) (K : ℕ) (Z : Program) :
    let v := rowWidth C R h
    let w := coeffWidth D R h
    let cap := bill plan K p n a b c d q v w s.pc Z
    totalTicks plan K p n a b c d v s.pc Z.length + 1 ≤ cap ∧
    totalTime plan K p n a b c d q v w s.pc Z + 1 ≤ cap := by
  have limits := e.ready.paid plan K Z
  rw [e.physical.pc] at limits
  exact combine (fee_bound p n a b c d s.pc).1 le_rfl limits

abbrev Recovery (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (t : State) (μ : PMF (Exit (Answer a b c n))) :=
  RecoverRows.Complete H Z T plan K (p.search n) (rowWidth C R h) (sizeBound p n a b c d)
    C p.decoder (coeffWidth D R h) D R h t μ

/-- The breakpoint, return law, cost and physical paths concern the same distribution. -/
structure Complete (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (s : State)
    (ν : PMF (Exit (Answer a b c n))) : Prop where
  physical : Segment H s (totalTicks plan K p n a b c d (rowWidth C R h) s.pc Z.length) ν
  joint : ν.map Exit.value =
    (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map (RecoverRows.answer R h)
  traced : ∃ t μ, Return H p C D R h s t ∧ Recovery H Z T plan K p C D R h t μ ∧
    ν = μ.map (Exit.after (ticks n))
  paid : ∀ y ∈ ν.support,
    y.state.time ≤ s.time + totalTime plan K p n a b c d q (rowWidth C R h)
      (coeffWidth D R h) s.pc Z ∧ y.state.peak ≤ s.peak + 2*(y.state.time-s.time)

theorem prepend (well : WellFormed s) (e : Return H p C D R h s t)
    (part : Recovery H Z T plan K p C D R h t ν) :
    Complete H Z T plan K p C D R h s (ν.map (Exit.after (ticks n))) := by
  have seg := part.physical.prepend e.run_eq
  rw [e.physical.pc] at seg
  refine ⟨seg, ?_, ⟨_, _, e, part, rfl⟩, ?_⟩
  · rw [PMF.map_comp]
    exact part.law
  intro y hy
  have peak := peak_le_initial_plus_twice_elapsed H _ s y.state well (seg.physical y hy)
  refine ⟨?_, peak⟩
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have price := (part.paid z hz).1
  rw [e.physical.pc] at price
  exact (price.trans (Nat.add_le_add_right e.time _)).trans_eq (Nat.add_assoc ..)

theorem execute (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Complete H Z T plan K p C D R h s ν := by
  obtain ⟨t, e, next⟩ := handoff r live well here
  obtain ⟨μ, part⟩ := RecoverRows.execute_cleared fit calls rate e.ready next
  exact ⟨_, prepend well e part⟩

theorem Complete.observed (e : Complete H Z T plan K p C D R h s ν) :
    ν.map (fun y => RecoverRows.observe p.decoder n y.state.mem) =
      (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
        (fun i => (Rectangle.indices i, R.decode h i)) := by
  obtain ⟨_, _, _, part, rfl⟩ := e.traced
  rw [PMF.map_comp]
  exact part.observed

theorem Complete.coefficients (e : Complete H Z T plan K p C D R h s ν) :
    Segment H s (totalTicks plan K p n a b c d (rowWidth C R h) s.pc Z.length)
      (ν.map (fun y => Exit.mk y.value.2 y.state y.ticks)) :=
  e.physical.map Prod.snd

#print axioms Return.charge
#print axioms prepend
#print axioms execute
#print axioms Complete.observed
#print axioms Complete.coefficients

end CVPRelease.RectSetup
