import ExactCVP.ReleaseDebitPrefix

/-! # Starting the online balance from the signed first gate -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Mask the signed balance by the first bit, and initialize the empty
traversal flag to that bit. No temporary or control words are needed. -/
def seedOps : Ops := [.mul r[135] r[212] r[210], .mul r[136] r[210] r[210]]
def seed : Text := block seedOps
def seedCells : Finset ℕ := {135, 136}

theorem seed_clean : coinFree (lowered seed) = true := rfl
theorem seed_size : (lowered seed).size = 2 := rfl

structure Initialized (d : Request) (m : Memory) : Prop extends d.Ready m where
  credit : m 135 = ((d.cap - d.total : ℕ) : ℤ)
  flag : m 136 = (d.pass.toNat : ℤ)

variable {w : Window} {B : ℕ} {d : Request} {m u : Memory} {P : Program} {s : State}

theorem ready_frame (ready : d.Ready m) (fr : SameOutside seedCells m u) : d.Ready u :=
  ⟨⟨(fr _ (by decide)).trans ready.n, (fr _ (by decide)).trans ready.h,
     (fr _ (by decide)).trans ready.q, (fr _ (by decide)).trans ready.u,
     (fr _ (by decide)).trans ready.v, (fr _ (by decide)).trans ready.pairs⟩,
   (fr _ (by decide)).trans ready.bit, (fr _ (by decide)).trans ready.balance⟩

theorem seed_run (r : Room w d.n B) (ready : d.Ready m)
    (wide : bits (m 212) ≤ (w.env 0).width) :
    Runs w seed m 2 seedCells (Initialized d) := by
  have hi := r.bank
  have wb : bits (m 210) ≤ (w.env 0).width := by
    rw [ready.bit]
    exact r.small (by cases d.pass <;> decide)
  suffices h : Runs w seed m 2 seedCells (fun z =>
      z 135 = ((d.cap - d.total : ℕ) : ℤ) ∧ z 136 = (d.pass.toNat : ℤ)) from
    h.result fun _ fr out => ⟨ready_frame ready fr, out.1, out.2⟩
  apply Runs.block
  · simp [seedOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wide, wb]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, Op.writeAddress, seedCells]
  · cases pass : d.pass with
    | false =>
      have no : ¬d.total ≤ d.cap := fun h => by rw [d.pass_iff.mpr h] at pass; contradiction
      simp [seedOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        ready.bit, pass, Nat.sub_eq_zero_of_le (by omega : d.cap ≤ d.total)]
    | true =>
      simp [seedOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ready.balance,
        ready.bit, pass, Nat.cast_sub (d.pass_iff.mp pass)]

/-- Use exactly the first gate's window. A negative balance is read as
a signed integer and yields zero credit and a zero flag. -/
theorem seed_correct (r : Room w d.n B) (fit : d.Fits B) (ready : d.Ready m) :
    TileCount.Certificate w seed m d.n B 257 2 seedCells (Initialized d) := by
  have localRoom : Room (localWindow d.n B 257) d.n B := ⟨by change 256 < 257; decide, le_rfl⟩
  apply TileCount.certify r r.bank (by rw [seed_size]; decide)
  apply seed_run localRoom ready
  rw [ready.balance]
  exact (localRoom.cap d).diff (localRoom.total fit)

/-- The standalone initializer needs only the signed balance width. -/
theorem seed_placed (ready : d.Ready s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered seed) s.pc)) :
    let b := bits (s.mem 212)
    let localBank := localWindow d.n b 257
    ∃ z : State, z.pc = s.pc + 2 ∧ z.halted = false ∧ run P 2 s = PMF.pure z ∧
      Span localBank z.pc P s z 2 ∧ Initialized d z.mem ∧ SameOutside seedCells s.mem z.mem ∧
      WritePrefix P s 2 seedCells ∧ AccessBelow P s 2 257 ∧
      z.time ≤ s.time + TileCount.bitCost d.n b 9 (addressBits s.pc) 2 := by
  intro b localBank
  have r : Room localBank d.n b := ⟨by change 256 < 257; decide, le_rfl⟩
  have wide : bits (s.mem 212) ≤ (localBank.env 0).width := by
    change b ≤ _
    simp only [Window.env, localBank, localWindow]
    omega
  have cert := TileCount.certify r r.bank (by rw [seed_size]; decide) (seed_run r ready wide)
  obtain ⟨u, j, _, le, init, fr, _, all⟩ := cert
  obtain ⟨z, mem, pc, running, pure, span, _, pre, seen, _, time⟩ := all P s rfl live placed
  subst u
  rw [seed_size] at pc
  rw [show addressBits 257 = 9 by decide] at time
  have exactTicks : j = 2 := by
    have first : P[s.pc]? = some (.mul 135 212 210) := placed 0 (by change 0 < 2; decide)
    have low : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases low with rfl | rfl | eq
    · have same : s = z :=
        (PMF.mem_support_pure_iff z s).mp (pure ▸ (PMF.mem_support_pure_iff s s).mpr rfl)
      rw [same] at pc
      omega
    · rw [run_one, step_deterministic P s _ live first (by simp) (by simp)] at pure
      have same : deterministicState s (.mul 135 212 210) = z := by
        apply (PMF.mem_support_pure_iff _ _).mp
        rw [← pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      rw [← same] at pc
      change s.pc+1 = s.pc+2 at pc
      omega
    · exact eq
  subst j
  exact ⟨z, pc, running, pure, span, init, fr, pre, seen, time⟩

#print axioms seed
#print axioms seed_correct
#print axioms seed_placed

end CVPRelease.Debit
