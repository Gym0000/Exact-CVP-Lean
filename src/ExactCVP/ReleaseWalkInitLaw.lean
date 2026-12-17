import ExactCVP.ReleaseWalkInitCost

/-! # The actual joint law at the next instruction -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

variable {N h base dst tape p F : ℕ} {x : Block N} {s z : State} {H : Program}
  {r : Ticket (Walk.multiplierBits N (height x))}
  {ret : Ticket (Walk.multiplierBits N (height x)) → State}

/-- Observation only. The underlying word at 215 already lies in range. -/
def read (L : ℕ) (m : ℕ → ℤ) : Fin (Nat.pow 2 L) := TapeRAM.ticketOfWord L (m 215)

/-- Label the caller's real exit with its register value and elapsed ticks.
This distribution does not use a chosen return function. -/
noncomputable def law (H : Program) (s : State) (N h : ℕ) :
    PMF (Adaptive.Draw (Walk.multiplierBits N h)) :=
  (run H (ticks N h) s).map fun z => ⟨read (Walk.multiplierBits N h) z.mem, z, ticks N h⟩

theorem Post.read_eq (a : Post z.mem x base dst tape p F r) :
    read (Walk.multiplierBits N (height x)) z.mem = r := by
  apply Fin.ext
  change (z.mem 215).toNat % 2^Walk.multiplierBits N (height x) = r.val
  rw [a.word, Int.toNat_natCast, Nat.mod_eq_of_lt r.isLt]

theorem Post.request (a : Post z.mem x base dst tape p F r) :
    let h := height x
    BlockABI.Request z.mem N (padSize N h) base dst (2^(h+3)) r.val (h-1) 0 0 :=
  a.cursor.request (WalkState.State.valid_initial _) a.fixed

theorem Post.first (a : Post z.mem x base dst tape p F r) (hN : 0 < N) :
    let h := height x
    let P := padSize N h
    WalkState.State.read z.mem = WalkState.State.initial h ∧
    WalkState.requested hN P z.mem = CVP.Checks.AVW.Minimum.input hN x P (2^(h+3)) r.val (h-1) 0 0 :=
  ⟨a.cursor.read, WalkState.requested_eq hN a.input.encoded a.request⟩

/-- Endpoint facts independent of any later hardware or site invariant. -/
structure Return (s z : State) (x : Block N) (base dst tape p F : ℕ)
    (r : Ticket (Walk.multiplierBits N (height x))) : Prop where
  pc : z.pc = s.pc + 82
  live : z.halted = false
  post : Post z.mem x base dst tape p F r
  same : SameOutside (writes tape N (height x)) s.mem z.mem
  clock : z.time ≤ s.time + time N (height x) p F s.pc
  peak : z.peak ≤ TapeRAM.baseline s + 2 * time N (height x) p F s.pc
  sparse : space z.mem ≤ TapeRAM.baseline s + 2 * time N (height x) p F s.pc
  well : WellFormed s → WellFormed z

/-- A complete trace witness. All the following projections refer to
one and the same run and one and the same family of physical states. -/
structure Run (H : Program) (s : State) (x : Block N) (base dst tape p F : ℕ)
    (ret : Ticket (Walk.multiplierBits N (height x)) → State) : Prop where
  input : Input s.mem x base dst tape p F
  live : s.halted = false
  placed : At H s.pc (code s.pc)
  path : ∃ v mid draw, Phases (window N (height x) p F) H s N (height x) tape p v mid draw ret
  resources : Resources H s N (height x) tape p F

theorem execute (a : Input s.mem x base dst tape p F) (live : s.halted = false)
    (placed : At H s.pc (code s.pc)) :
    ∃ ret, Run H s x base dst tape p F ret := by
  have top : 257 < F := a.tapeHigh.trans ((Nat.le_add_right ..).trans a.fits)
  have pos : 0 < height x := Nat.succ_pos _
  obtain ⟨v, mid, draw, ret, path⟩ := phases (room N (height x) p top) pos a.tapeHigh a.fits
    a.toArgs live placed
  exact ⟨ret, a, live, placed, ⟨v, mid, draw, path⟩,
    resources pos a.tapeHigh a.fits a.toArgs live placed⟩

namespace Run

variable (e : Run H s x base dst tape p F ret)
include e

theorem call : Call (window N (height x) p F) H s (ticks N (height x)) 82
    (writes tape N (height x)) (numberLaw (Walk.multiplierBits N (height x))) ret := by
  obtain ⟨_, _, _, path⟩ := e.path
  exact path.call

theorem returned (r : Ticket (Walk.multiplierBits N (height x))) :
    Return s (ret r) x base dst tape p F r := by
  obtain ⟨_, _, _, path⟩ := e.path
  have mem := e.call.physical (numberLaw_mem r)
  obtain ⟨live, fr, time, peak, sparse⟩ := e.resources.safe _ le_rfl _ mem
  exact ⟨e.call.pc r, live, (path.saved e.input.tapeHigh r).post e.input fr,
    fr, time, peak, sparse, fun wf => Verdict.run_wellFormed _ _ wf mem⟩

theorem all_prefix {j : ℕ} (hj : j ≤ ticks N (height x)) (hz : z ∈ (run H j s).support) :
    z.halted = false ∧ Input z.mem x base dst tape p F ∧
    SameOutside (writes tape N (height x)) s.mem z.mem ∧
    z.time ≤ s.time + time N (height x) p F s.pc ∧
    z.peak ≤ TapeRAM.baseline s + 2 * time N (height x) p F s.pc ∧
    space z.mem ≤ TapeRAM.baseline s + 2 * time N (height x) p F s.pc := by
  obtain ⟨live, fr, rest⟩ := e.resources.safe j hj z hz
  exact ⟨live, e.input.frame fr, fr, rest⟩

/-- Exact joint distribution, including the state, time, peak and PC.
It is obtained by reading word 215 from the physical run. -/
theorem joint :
    law H s N (height x) = TapeRAM.exits
      (Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N (height x)))) ret
      (ticks N (height x)) := by
  rw [law, e.call.law, PMF.map_comp, TapeRAM.exits]
  apply congrArg (PMF.map · (numberLaw (Walk.multiplierBits N (height x))))
  funext a
  simp only [Function.comp_apply, (e.returned a).post.read_eq]

theorem segment :
    Flow.Segment H s (ticks N (height x)) (law H s N (height x)) := by
  rw [e.joint]
  exact e.call.segment

theorem marginal :
    (law H s N (height x)).map Flow.Exit.value =
      Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N (height x))) := by
  rw [e.joint, TapeRAM.exits_value]

theorem valid {y : Adaptive.Draw (Walk.multiplierBits N (height x))}
    (hy : y ∈ (law H s N (height x)).support) :
    y.ticks = ticks N (height x) ∧ Return s y.state x base dst tape p F y.value := by
  rw [e.joint] at hy
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact ⟨rfl, e.returned a⟩

/-- Every possible ticket, even all zeros or all ones, has a physical
state. In particular two distinct tickets cannot share an exit state. -/
theorem support (r : Ticket (Walk.multiplierBits N (height x))) :
    (⟨r, ret r, ticks N (height x)⟩ : Adaptive.Draw _) ∈ (law H s N (height x)).support := by
  rw [e.joint]
  exact (PMF.mem_support_map_iff ..).mpr ⟨r, numberLaw_mem r, rfl⟩

theorem injective : Function.Injective ret := by
  intro a b hab
  have same := congrArg (fun z : State => read (Walk.multiplierBits N (height x)) z.mem) hab
  exact (e.returned a).post.read_eq.symm.trans
    (same.trans (e.returned b).post.read_eq)

theorem observe :
    (run H (ticks N (height x)) s).map
      (fun u => (u.mem 215, WalkState.State.read u.mem)) =
    (Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N (height x)))).map
      (fun a => ((a.val : ℤ), WalkState.State.initial (height x))) := by
  rw [e.call.law, PMF.map_comp]
  apply congrArg (PMF.map · (numberLaw (Walk.multiplierBits N (height x))))
  funext a
  exact Prod.ext (e.returned a).post.word (e.returned a).post.cursor.read

/-- The actual bits left on the tape pack to the same multiplier. -/
theorem tape_joint :
    let L := Walk.multiplierBits N (height x)
    (run H (ticks N (height x)) s).map (fun z => (Draw.observe tape L z, z.mem 215)) =
      (TapeRAM.tapeLaw L).map (fun t => (t, ((Draw.ticket t).val : ℤ))) := by
  intro L
  rw [e.call.law, TapeRAM.numberLaw_eq, ← Draw.fairBits_ticket, ← TapeRAM.tapeLaw_fair,
    PMF.map_comp, PMF.map_comp]
  apply congrArg (PMF.map · (TapeRAM.tapeLaw L))
  funext t
  have a := (e.returned (Draw.ticket t)).post
  refine Prod.ext ?_ a.word
  funext i
  change decide ((ret (Draw.ticket t)).mem (tape+i.val) = 2) = t i
  rw [a.resident t rfl i]
  cases t i <;> decide

theorem resume (extra : ℕ) :
    run H (ticks N (height x) + extra) s =
      (Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N (height x)))).bind
        fun a => run H extra (ret a) := e.call.resume extra

end Run

#print axioms read
#print axioms execute
#print axioms Run.joint
#print axioms Run.all_prefix
#print axioms Run.observe
#print axioms Run.tape_joint
#print axioms Run.segment
#print axioms Run.valid

end CVPRelease.WalkInit
