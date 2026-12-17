import ExactCVP.ReleasePickRowJoin

/-! Arbitrary placement of both calls with the exact intermediate PC and memory. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)
variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

variable {s y z : State} {P : Program} {fuel : ℕ}

theorem reverse_schedule
    (layout : ReverseRAM.Layout W (x.reverse a) (15*d+r) k x.w x.p H Y)
    (g : ReverseRAM.Bounds x.problem H Y) (h : Handoff x a y.mem)
    (f : Return W ReverseRAM.text y z fuel (ReverseRAM.writes a.vec k))
    (code : At P y.pc (fragment ctl (lowered ReverseRAM.text) y.pc)) :
    ReverseRAM.Schedule W P (y.pc+27) y x.problem (x.reverse a) H Y k fuel := by
  obtain ⟨_,j,path,schedule⟩ := ReverseRAM.text_schedule layout g h.reverse f.start code
  obtain ⟨v,_,pc,_,all⟩ := path y rfl
  rw [ReverseRAM.text_size] at pc
  have le := (ReverseRAM.local_prefix f.steps f.start code).no_early (all P f.start code _ le_rfl).run pc
  have ge := (ReverseRAM.local_prefix path f.start code).no_early (f.placed P code _ le_rfl).run f.pc
  exact Nat.le_antisymm le ge ▸ schedule

/-- The same two states witness the exact read log up to the handoff, the
reverse visits, and the charged execution of the concatenated fragment. -/
structure Execution (P : Program) (s y z : State) (x : Leaf d r D k) (a : Bases)
    (H Y fuel : ℕ) : Prop where
  first : Return (x.joinedWindow a H Y) pickAndCopy s y x.batch.ticks (writes a.vec (15*d+r) k)
  loadTrace : Ticket.Executed P (writes a.vec (15*d+r) k) s x.batch.ticks (x.batch.reads a)
  handoff : Handoff x a y.mem
  picked : run P x.batch.ticks s = PMF.pure y
  second : Return (x.joinedWindow a H Y) ReverseRAM.text y z fuel (ReverseRAM.writes a.vec k)
  reversed : run P fuel y = PMF.pure z
  visits : ReverseRAM.Schedule (x.joinedWindow a H Y) P (y.pc+27) y
    x.problem (x.reverse a) H Y k fuel
  result : Joined x a H Y z.mem
  charged : Charged (x.joinedWindow a H Y) P text s z (x.batch.ticks+fuel)
    (x.joinedCost H Y) (x.joinedTime a s.pc H Y) (joinedWrites a.vec (15*d+r) k)
  preserved : ∀ j ≤ x.batch.ticks+fuel, ∀ v ∈ (run P j s).support, Shared x a v.mem ∧
    ∀ l, 256 < l → (l < a.vec ∨ a.vec+(15*d+r) ≤ l) → v.mem l = s.mem l

theorem Execution.runs (e : Execution P s y z x a H Y fuel) :
    Runs (x.joinedWindow a H Y) text s.mem (x.joinedCost H Y)
      (joinedWrites a.vec (15*d+r) k) (Joined x a H Y) :=
  e.charged.toReturn.runs e.charged.count e.result

theorem Execution.pcs (e : Execution P s y z x a H Y fuel) :
    y.pc = s.pc+103 ∧ z.pc = s.pc+486 ∧ z.halted = false :=
  ⟨e.first.pc,e.charged.pc,e.charged.live⟩

/-- Host, initial clock, peak, old scratch and trailing code are unrestricted.
The length of the host does not enter the charge. -/
theorem joined_placed (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y)
    (hp : 1 ≤ x.p) (fields : Chart x H) (h : Input x a s.mem) (live : s.halted = false) :
    ∃ y z fuel, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) →
      Execution P s y z x a H Y fuel := by
  obtain ⟨u,path,out,v,fuel,steps,limit,result,frame,pre⟩ := stages b hv hy hp fields h
  obtain ⟨y,mem,f⟩ := returning live path.steps path.frame path.prefixIn
  subst u
  obtain ⟨z,mem,g⟩ := returning f.live steps frame pre
  subst v
  refine ⟨y,z,fuel,fun host code => ?_⟩
  have second : At host y.pc (fragment ctl (lowered ReverseRAM.text) y.pc) := f.pc ▸ code.second
  have rate := price_le hv a s.pc (joinedWidth (15*d+r) x.xs.length x.p H Y)
    (size := 486) le_rfl (joined_bound hv H Y)
  rw [← ScalarBounds.bits_eq_size x.xs.length] at rate
  have charged := (f.seq g).charge text_clean (Nat.add_le_add (ticks_le x.batch) limit) rate code
  have layout : ReverseRAM.Layout (x.joinedWindow a H Y) (x.reverse a) (15*d+r) k x.w x.p H Y :=
    reverse_layout b (le_max_right ..)
  refine ⟨f, path.trace host s rfl live code.first, out, (f.placed host code.first _ le_rfl).run,
    g, (g.placed host second _ le_rfl).run,
    reverse_schedule layout (x.reverse_bounds hp hy fields) out g second,
    result, charged, fun _ hj _ hv' => ?_⟩
  have fr := charged.during hj hv'
  exact ⟨h.shared.frame b fr, fun _ hi away => joined_kept fr hi x.hk away⟩

end CVPRelease.PickRow
