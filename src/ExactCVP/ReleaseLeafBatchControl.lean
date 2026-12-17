import ExactCVP.ReleaseLeafBatchRegisters

/-! Physical controls of a pass and uniform bounds for its one fresh call. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

def Job.R (J : Job d r D c) :=
  EndLeaf.size J.q.base J.a J.p J.dst (J.site+15) J.H J.Y + ScalarBounds.bits J.k + (15*d+r) + 12

/-- The same price as the library window, using executable logarithms. -/
def Job.rate (J : Job d r D c) :=
  let A := ScalarBounds.bits (max J.W.hi J.limit)
  1 + 3*A + Nat.pow (J.W.width+A+2+1) 2

theorem Job.rate_eq (J : Job d r D c) : J.rate = J.W.unit J.limit := by
  simp only [rate,ScalarBounds.bits_eq_size]
  rfl

def Job.leafTicks (J : Job d r D c) := EndLeaf.tickFactor * Nat.pow J.R 5
def Job.leafTime (J : Job d r D c) := EndLeaf.timeFactor * Nat.pow J.R 21
def Job.roundTicks (J : Job d r D c) := 1 + (J.leafTicks + 13)
def Job.roundTime (J : Job d r D c) := J.leafTime + J.rate * 14
def Job.ticks (J : Job d r D c) := 10 + (J.k * J.roundTicks + 3)
def Job.time (J : Job d r D c) := J.rate * 13 + J.k * J.roundTime

theorem Job.ptr_bits (J : Job d r D c) (hi : i ≤ J.k) :
    (J.ptr i).size ≤ J.dst.size + J.k.size + (15*d+r) + 1 := by
  have prod := ScalarBounds.size_mul (Nat.size_le_size hi) (Setup.size_self (15*d+r))
  exact ScalarBounds.size_add (by omega) (prod.trans (by omega))

theorem Job.fresh_bound (J : Job d r D c) (hi : i ≤ J.k) :
    let cap := EndLeaf.freshCap J.q J.a J.p (J.ptr i) J.site J.H J.Y
    cap.ticks ≤ J.leafTicks ∧ cap.time ≤ J.leafTime := by
  intro cap
  have e := J.ptr_bits hi
  have h : EndLeaf.size J.q.base J.a J.p (J.ptr i) (J.site+15) J.H J.Y ≤ J.R := by
    simp only [R,EndLeaf.size,EndLeaf.radius,EndLeaf.baseBits,ScalarBounds.bits_eq_size]
    omega
  obtain ⟨ticks,time⟩ := EndLeaf.freshCap_le J.q J.a J.p (J.ptr i) J.site J.H J.Y
  exact ⟨ticks.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)),
    time.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))⟩

/-- Retain the real price trace, placement and prefix of each straight-line
block. It is also a library run to the very same memory. -/
abbrev Paid (J : Job d r D c) (P : Program) (t : Text) (s z : State)
    (k : ℕ) (E : Finset ℕ) :=
  PickRow.Charged J.W P t s z k k (J.rate*k) E

theorem pay {t : Text} {k : ℕ} {E : Finset ℕ} (path : Edge.ExactRun J.W t s.mem u k E)
    (clean : coinFree (lowered t) = true) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) (fit : s.pc + (lowered t).size ≤ J.limit) :
    ∃ z, z.mem = u ∧ Paid J P t s z k E := by
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path.steps path.frame path.writes
  have addr := Nat.size_le_size (max_le_max_left J.W.hi fit)
  have le : J.W.unit (s.pc+(lowered t).size) ≤ J.rate := by
    rw [Job.rate_eq,MatVec.price_eq,MatVec.price_eq]
    change addressBits _ ≤ addressBits _ at addr
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)
  exact ⟨z,mem,ret.charge clean le_rfl (Nat.mul_le_mul_right _ le) code⟩

theorem paid_runs {t : Text} {k : ℕ} {E : Finset ℕ} (a : Paid J P t s z k E) :
    Runs J.W t s.mem k E (fun m => m = z.mem) := a.toReturn.runs le_rfl rfl

/-- At this PC the loop always fetches the test of register 101. -/
structure Head (J : Job d r D c) (P : Program) (i j : ℕ) (s : State) : Prop where
  ready : Ready J i j s.mem
  pc : s.pc = J.pc+10
  live : s.halted = false
  code : At P s.pc (fragment ctl (lowered loopText) s.pc)

theorem enter (b : J.Layout) (h : J.Input s.mem) (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z, Paid J P (block saveOps) s z 10 saveSet ∧ Head J P 0 J.k z := by
  obtain ⟨u,path,ready⟩ := save_exact b h
  obtain ⟨z,mem,paid⟩ := pay path rfl live code.first (by rw [save_size,pc,Job.limit]; omega)
  exact ⟨z,paid,mem.symm ▸ ready,by rw [paid.pc,save_size,pc],paid.live,paid.pc ▸ code.second⟩

theorem Head.word (h : Head J P i j s) : bits (s.mem 101) ≤ (J.W.env 0).width := by
  rw [h.ready.saved.left]
  have := h.ready.total
  exact address_word ((show j ≤ J.k by omega).trans J.room.2.1)

/-- The last test still executes the two-instruction exit jump. -/
structure Leave (J : Job d r D c) (P : Program) (i : ℕ) (s z : State) : Prop where
  start : Head J P i 0 s
  path : PickRow.Return J.W loopText s z 3 {256}
  span : Span J.W J.limit P s z 3
  ready : Ready J i 0 z.mem

theorem leave (b : J.Layout) (h : Head J P i 0 s) : ∃ z, Leave J P i s z := by
  have off : ¬0 < s.mem 101 := by rw [h.ready.saved.left]; simp
  have st : Steps J.W loopText s.mem (s.mem.update ctl 1) 3 :=
    Steps.whileDone off b.room h.word
  have fr := (SameOutside.refl ({256} : Finset ℕ) s.mem).update (show ctl ∈ _ by decide) 1
  obtain ⟨z,mem,ret⟩ := PickRow.returning h.live st fr (prefixIn_whileDone off (by decide))
  exact ⟨z,h,ret,ret.placed P h.code _ (by rw [loop_size,h.pc,Job.limit]; omega),
    mem.symm ▸ h.ready.control b⟩

/-- Certificate for the successful guard and the unique fresh site. -/
structure Guard (J : Job d r D c) (P : Program) (i j : ℕ) (s y : State) : Prop where
  start : Head J P i (j+1) s
  span : Span J.W J.limit P s y 1
  same : y.mem = s.mem
  pc : y.pc = J.site
  live : y.halted = false
  code : At P y.pc (fragment ctl (lowered body) y.pc)
  back : At P (y.pc+550) [.const ctl 1,.jmpPos ctl s.pc]

theorem guard_on (b : J.Layout) (h : Head J P i (j+1) s) : ∃ y, Guard J P i j s y := by
  have code : At P s.pc (fragment ctl (.whilePos 101 (lowered body)) s.pc) := h.code
  obtain ⟨test,_,piece,back⟩ := code.whileParts
  let y := testState 101 (s.pc+3) s
  have on : 0 < s.mem 101 := by rw [h.ready.saved.left]; omega
  have pc : y.pc = s.pc+3 := by simp [y,LinftySVP.Algorithm.Structured.testState_pc,on]
  have room := b.room
  refine ⟨y,h,Steps.testSpan h.live test (by rw [h.pc,Job.limit]; omega) (by omega) h.word,
    rfl,by rw [pc,h.pc]; rfl,rfl,pc.symm ▸ piece,?_⟩
  rw [pc,← body_size]
  exact back

variable {x y w : State}

/-- This is the whole deterministic tail of a successful iteration. -/
structure Back (J : Job d r D c) (P : Program) (i j : ℕ) (x z : State) : Prop where
  moves : ∃ w, Paid J P (block nextOps) x w 11 nextSet ∧
    At P w.pc [.const ctl 1,.jmpPos ctl (J.pc+10)] ∧ z = transfer ctl (J.pc+10) w
  span : Span J.W J.limit P x z 13
  frame : SameOutside (insert 256 nextSet) x.mem z.mem
  done : Head J P (i+1) j z

theorem go_back (b : J.Layout) (g : Guard J P i j s y)
    (pc : x.pc = y.pc+539) (live : x.halted = false)
    (fr : SameOutside (freshWrites J.q J.a (J.ptr i)) y.mem x.mem)
    {t : EndLeaf.Sample J.q}
    (out : EndLeaf.Output (J.q.withTape t) J.a J.p (J.ptr i) J.H J.Y x.mem) :
    ∃ z, Back J P i j x z := by
  rw [g.same] at fr
  obtain ⟨a,f⟩ := g.start.ready.after b fr out
  obtain ⟨m,path,ready⟩ := next_exact b g.start.ready.total a f out.destPtr
  have code : At P x.pc (fragment ctl (lowered (block nextOps)) x.pc) := by
    rw [pc,← EndLeaf.fresh_size]
    exact g.code.second
  have limit : x.pc+(lowered (block nextOps)).size ≤ J.limit := by
    rw [pc,g.pc,next_size,Job.site,Job.limit]
    omega
  obtain ⟨w,mem,paid⟩ := pay path rfl live code limit
  have jump : At P w.pc [.const ctl 1,.jmpPos ctl (J.pc+10)] := by
    rw [paid.pc,pc,next_size,← g.start.pc]
    exact g.back
  let z := transfer ctl (J.pc+10) w
  have eq : z.pc = s.pc := (LinftySVP.Algorithm.Structured.transfer_pc ..).trans g.start.pc.symm
  have span := (paid.placed P code J.limit limit).join
    (Steps.transferSpan paid.live jump (by rw [Job.limit]; omega) b.room)
  have wide : nextSet ⊆ insert 256 nextSet := Finset.subset_insert ..
  have done : Ready J (i+1) j z.mem := by
    rw [show z.mem = w.mem.update ctl 1 from transfer_mem ..,mem]
    exact ready.control b
  exact ⟨z,⟨w,paid,jump,rfl⟩,span,(paid.frame.mono wide).update (Finset.mem_insert_self ..) 1,
    done,LinftySVP.Algorithm.Structured.transfer_pc ..,rfl,eq.symm ▸ g.start.code⟩

#print axioms Job.R
#print axioms Job.rate
#print axioms Job.leafTicks
#print axioms Job.leafTime
#print axioms Job.fresh_bound
#print axioms enter
#print axioms leave
#print axioms guard_on
#print axioms go_back

end CVPRelease.LeafBatch
