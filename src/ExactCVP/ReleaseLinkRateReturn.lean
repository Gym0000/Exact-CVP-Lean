import ExactCVP.ReleaseLinkRateUniform

/-!
# Optional work between return and erasure

An output extractor can change caller memory and consume its own budget.
The theorem takes a supported run of that code. No output buffer is
assumed on an erroneous guest path, and erasure itself never reads one.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest Simulation CVPRelease.Flow
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- The clear loop may now have a different absolute address. -/
def separateFee (B pc size T : ℕ) (xs : List ℕ) (erasePC extra : ℕ) : ℕ :=
  let A := Invoke.allowance B pc size T xs
  A + extra + eraseBound B erasePC (xs.length + (T+1)) A

theorem separateFee_rate {B pc len T erasePC extra : Cost} {r b p q : ℝ}
    (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p) (hl : HasRate len r)
    (ht : HasRate T r) (hq : HasRate erasePC q) (he : HasRate extra r) (G : Program) :
    HasRate (fun n L => separateFee (B n L) (pc n L) G.length (T n L)
      (List.range (len n L+1)) (erasePC n L) (extra n L)) r := by
  have ha := allowance_rate hr hb hp hl ht G
  simp only [separateFee, List.length_range]
  exact (ha.add he).add (eraseBound_rate hr hb hq (capacity_rate hr hl ht) ha)

/-- Work before erasure need only leave a valid image for the same
journal. The frame starts at the end of that work so its output survives.
All three intervals run in the very same host. -/
theorem clear_after {H G : Program} {B pc T erasePC extra k : ℕ} {s u : State}
    {x : List Bool} {xs : List ℕ} {total : Memory → Prop}
    {μ : PMF (Exit Mark)} {y : Exit Mark} {g : Memory}
    (c : Invoke.Contract H G B pc s x xs T total μ) (hy : y ∈ μ.support)
    (high : 257 ≤ B) (well : WellFormed s)
    (work : u ∈ (run H k y.state).support) (fuel : k ≤ extra)
    (cost : u.time ≤ y.state.time + extra) (live : u.halted = false) (start : u.pc = erasePC)
    (place : Placed H erasePC (Clear.code erasePC))
    (regs : Regs B y.value.journal.length u.mem) (image : Image B g y.value.journal u.mem) :
    let fee := separateFee B pc G.length T xs erasePC extra
    let j := y.value.journal
    let ticks := y.ticks + k + Clear.steps j.length
    ∃ t : State, run H (Clear.steps j.length) u = PMF.pure t ∧
      ticks ≤ fee ∧ t ∈ (run H ticks s).support ∧
      t.halted = false ∧ t.pc = erasePC + (Clear.code erasePC).length ∧
      t.mem = Clear.erase B j.length u.mem ∧ Frame B u.mem t.mem ∧
      Regs B 0 t.mem ∧ Clean B t.mem ∧
      WritePrefix H u (Clear.steps j.length) (Clear.writes B j.length (Clear.dest B j)) ∧
      SameOutside (Clear.writes B j.length (Clear.dest B j)) u.mem t.mem ∧
      t.time = u.time + Clear.bill B j.length erasePC (Clear.dest B j) ∧
      t.time ≤ s.time + fee ∧ t.peak ≤ s.peak + 2 * fee := by
  intro fee j ticks
  obtain ⟨t,path,running,stop,mem,frame,rt,clean,pre,same,bill,steps,elapsed⟩ :=
    Clear.run_clear high live start place regs image
  obtain ⟨_,_,_,_,_,_,_,_,_,len,_⟩ := c.returned y hy
  obtain ⟨time, width, _⟩ := returned_costs c hy
  have budget := budget_le _ erasePC len width
  have full : t ∈ (run H ticks s).support := by
    have mid : u ∈ (run H (y.ticks+k) s).support := by
      rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨y.state,c.physical.physical y hy,work⟩
    unfold ticks
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨u,mid,by rw [show j = _ from rfl, path,
      PMF.mem_support_pure_iff]⟩
  have bound := (c.physical.bounded y hy).trans (ticks_le_allowance B pc G.length T xs)
  have finish : t.time ≤ s.time + fee := by
    have before := cost.trans (Nat.add_le_add_right time extra)
    exact (elapsed.trans (Nat.add_le_add before budget)).trans_eq (by
      simp only [fee, separateFee, Nat.add_assoc])
  have peak := peak_le_initial_plus_twice_elapsed _ _ _ _ well full
  exact ⟨t,path,Nat.add_le_add (Nat.add_le_add bound fuel) (steps.trans budget),full,
    running,stop,mem,frame,rt,clean,pre,same,bill,finish,by omega⟩

/-- The zero-length intermediate run gives exactly the adjacent price. -/
theorem separateFee_zero (B pc size T : ℕ) (xs : List ℕ) :
    separateFee B pc size T xs (boundary pc size) 0 = reserve B pc size T xs := rfl

end CVPRelease.LinkRate
