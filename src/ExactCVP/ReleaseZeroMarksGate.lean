import ExactCVP.ReleaseZeroMarksWrite

/-! # A placed child-count test

The positive text may itself flip coins. Only the instructions fetched on
the actual empty path are required to be direct and deterministic.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open LinftySVP.Algorithm (Instr run_one constState step_const)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {m v : Memory} {F n u N j : ℕ} {s z : State} {P : Program} {yes : Text}

/-- Place the whole positive preparation behind the first instruction. -/
def gate (yes : Text) : Text := .ifPos r[221] yes reserve

def image (t : Text) (pc : ℕ) : Program := fragment ctl (lowered t) pc

def emptySet : Finset ℕ := insert 256 registers

theorem gate_size (yes : Text) : (lowered (gate yes)).size = 9 + (lowered yes).size := by
  change (lowered yes).size + 6 + 3 = _
  omega

theorem first (code : At P s.pc (image (gate yes) s.pc)) :
    P[s.pc]? = some (.jmpPos 221 (s.pc+9)) :=
  (Returning.if_parts code).1

theorem empty_low {i : ℕ} (a : i ∈ emptySet) : i ≤ 256 := by
  rcases Finset.mem_insert.mp a with h | h
  · exact h.le
  · exact (reg_low h).le

theorem empty_exact (yes : Text) (hi : 256 < F) (a : Input 0 F n u m) (fresh : Clean F m) :
    ∃ v, Edge.ExactRun (window F n u) (gate yes) m v 9 emptySet ∧
      Rows F n u (zeros n u) v := by
  obtain ⟨v,e,h,_⟩ := reserve_exact hi a.toArgs fresh
  have off : ¬ 0 < m 221 := by rw [a.children]; simp
  have room : ctl < (window F n u).hi := by change 256 < F+u*n+n+u; omega
  have small : bits (m 221) ≤ ((window F n u).env 0).width := by
    rw [a.children]; exact Nat.zero_le _
  have path := e.enlarge (show registers ⊆ emptySet from Finset.subset_insert ..)
  have both : Build.Trace (window F n u) emptySet (gate yes) m (v.update ctl 1) 9 :=
    Build.Trace.ifNonpos (r := r[221]) off room small (by decide)
      ⟨path.steps,path.frame,path.writes⟩
  refine ⟨_,⟨both.steps,both.frame,both.writes⟩,h.keep hi ?_⟩
  intro i b
  rw [Finsupp.update_apply,ite_eq_right (show i ≠ ctl by change i ≠ 256; omega)]

theorem empty_runs (yes : Text) (hi : 256 < F) (a : Input 0 F n u m) (fresh : Clean F m) :
    Runs (window F n u) (gate yes) m 9 emptySet (Rows F n u (zeros n u)) := by
  obtain ⟨_,e,out⟩ := empty_exact yes hi a fresh
  exact e.runs out

/-- This predicate excludes even indirect reads of an unused descriptor. -/
def direct : Instr → Bool
  | .const _ _ | .add _ _ _ | .mul _ _ _ | .jmpPos _ _ => true
  | _ => false

theorem direct_access {i : Instr} (a : direct i = true) (m : Memory) :
    (∀ dst, i ≠ .randBit dst) ∧ Chunks.indirect m (some i) = none := by
  cases i <;> simp_all [direct,Chunks.indirect]

/-- Every supported prefix fetches either the initial test, a header
operation, or one of the two instructions of the final transfer. -/
theorem empty_fetch (hi : 256 < F) (a : Input 0 F n u s.mem)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc)) :
    ∀ j < 9, ∀ z ∈ (run P j s).support, ∃ i, P[z.pc]? = some i ∧ direct i = true ∧
      s.pc ≤ z.pc ∧ z.pc < s.pc+9 := by
  have head := first code
  obtain ⟨_,placed,back,_⟩ := Returning.if_parts code
  let x := testState 221 (s.pc+9) s
  have pc : x.pc = s.pc+1 := by
    simp [x,LinftySVP.Algorithm.Structured.testState_pc,a.children]
  have atX : At P x.pc (fragment ctl (lowered reserve) x.pc) := pc ▸ placed
  have start : run P 1 s = PMF.pure x := test_run live head
  obtain ⟨_,e,_,_⟩ := prepare_exact hi a.toArgs
  obtain ⟨y,_,ret⟩ := PickRow.returning (s := x) rfl e.steps e.frame e.writes
  have mid := (ret.placed P atX _ le_rfl).run
  have yp : y.pc = s.pc+7 := by rw [ret.pc,reserve_size,pc]
  have tail : At P y.pc [.const ctl 1,.jmpPos ctl (s.pc+9+(lowered yes).size)] := by
    rw [ret.pc,pc]
    exact back
  rintro (_ | j) bound z hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨_,head,rfl,le_rfl,by omega⟩
  rw [Nat.add_comm,run_add,start,PMF.pure_bind] at hz
  by_cases b : j < 6
  · obtain ⟨i,inside,fetch⟩ := MatVec.fetch_local (z := x) e rfl (show x.halted = false by rfl)
      atX j b z hz
    have clean : (fragment ctl (lowered reserve) x.pc).all direct = true := rfl
    have short := (ret.placed _ (EndLeaf.short_at _ _) _ le_rfl).run
    have l := EndLeaf.local_control (count := 6) atX
      (fun _ h _ mem => MatVec.live_prefix short ret.live h mem)
    obtain ⟨lo,up,_⟩ := l.2 j b z hz
    rw [LinftySVP.Algorithm.Structured.fragment_length,reserve_size] at up
    exact ⟨i,fetch,List.all_eq_true.mp clean _ inside,by omega,by omega⟩
  have fetch : P[y.pc]? = some (.const ctl 1) := by simpa using tail 0 (by simp)
  rcases show j = 6 ∨ j = 7 by omega with rfl | rfl
  · rw [mid,PMF.mem_support_pure_iff] at hz
    subst z
    exact ⟨_,fetch,rfl,by omega,by omega⟩
  · rw [show 7 = 6+1 from rfl,run_add,mid,PMF.pure_bind,run_one,
      step_const P y ctl 1 ret.live fetch,PMF.mem_support_pure_iff] at hz
    subst z
    change ∃ i, P[y.pc+1]? = some i ∧ direct i = true ∧ s.pc ≤ y.pc+1 ∧ y.pc+1 < s.pc+9
    exact ⟨.jmpPos ctl (s.pc+9+(lowered yes).size),by simpa using tail 1 (by simp),
      rfl,by omega,by omega⟩

/-- Executable logarithmic unit price for a placed library window. -/
def rate (w : Window) (limit : ℕ) : ℕ :=
  let b := ScalarBounds.bits (max w.hi limit)
  1 + 3*b + Nat.pow (w.width+b+2+1) 2

theorem rate_eq (w : Window) (limit : ℕ) : rate w limit = w.unit limit := by
  rw [rate,ScalarBounds.bits_eq_size]
  rfl

def emptyCost (yes : Text) (pc F n u : ℕ) :=
  rate (window F n u) (pc+(lowered (gate yes)).size) * 9

structure Empty (yes : Text) (P : Program) (s z : State) (F n u : ℕ) : Prop where
  path : PickRow.Return (window F n u) (gate yes) s z 9 emptySet
  output : Rows F n u (zeros n u) z.mem
  returned : run P 9 s = PMF.pure z
  writes : WritePrefix P s 9 emptySet
  time : z.time ≤ s.time + emptyCost yes s.pc F n u
  route : LeafBatch.Route P s.pc z.pc emptySet s z 9
  fetch : ∀ j < 9, ∀ y ∈ (run P j s).support, ∃ i, P[y.pc]? = some i ∧ direct i = true ∧
    s.pc ≤ y.pc ∧ y.pc < s.pc+9

theorem empty_placed (hi : 256 < F) (a : Input 0 F n u s.mem) (fresh : Clean F s.mem)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc)) :
    ∃ z, Empty yes P s z F n u := by
  obtain ⟨_,e,out⟩ := empty_exact yes hi a fresh
  obtain ⟨z,mem,ret⟩ := PickRow.returning live e.steps e.frame e.writes
  have span := ret.placed P code _ le_rfl
  exact ⟨z,ret,mem.symm ▸ out,span.run,ret.written P s rfl live code,
    by rw [emptyCost,rate_eq]; exact span.time,LeafBatch.Route.returning ret code,
    empty_fetch hi a live code⟩

theorem Empty.high (e : Empty yes P s z F n u) (b : j ≤ 9)
    {y : State} (h : y ∈ (run P j s).support) (i : ℕ) (hi : 256 < i) : y.mem i = s.mem i :=
  e.writes.frame j b y h i (fun a => hi.not_ge (empty_low a))

theorem Empty.no_coins (e : Empty yes P s z F n u) (b : j < 9)
    {y : State} (h : y ∈ (run P j s).support) :
    (∀ dst, P[y.pc]? ≠ some (.randBit dst)) ∧ Chunks.indirect y.mem P[y.pc]? = none := by
  obtain ⟨i,hit,d,_⟩ := e.fetch j b y h
  rw [hit]
  exact ⟨fun dst ne => (direct_access d y.mem).1 dst (Option.some.inj ne),(direct_access d y.mem).2⟩

theorem Empty.fees (e : Empty yes P s z F n u) :
    ∃ q ops, LeafBatch.Trace P s.pc z.pc emptySet s z 9 q ops ∧
      z.time = s.time + ∑ i ∈ Finset.range 9, instructionCost (q i).mem (ops i) ∧
      z.peak = max s.peak ((Finset.range 9).sup fun i => space (q (i+1)).mem) := by
  obtain ⟨q,ops,tr⟩ := e.route.trace
  exact ⟨q,ops,tr,(tr.fees e.time).1,(tr.fees e.time).2.2⟩

/-- The dirty variant also returns at any caller address, with its exact
log and a charged prefix certificate. Only the continuation must be clean. -/
theorem dirty_placed (hi : 256 < F) (a : Args F n u s.mem)
    (tail : Clean (stop F n u) s.mem) (live : s.halted = false)
    (code : At P s.pc (image writeZeros s.pc)) :
    ∃ z, PickRow.Charged (window F n u) P writeZeros s z (writeTicks n u) (writeTicks n u)
      (rate (window F n u) (s.pc+15)*writeTicks n u) (writeSet F n u) ∧
      Rows F n u (zeros n u) z.mem ∧ Chunks.Follows P s (writeLog F n u) := by
  obtain ⟨v,e,h,data,obs⟩ := write_exact hi a
  obtain ⟨z,mem,ret⟩ := PickRow.returning live e.steps e.frame e.writes
  subst v
  refine ⟨z,ret.charge write_clean le_rfl (by rw [rate_eq,write_size]) code,
    ⟨h.header,h.cursor,zeros_length ..,data,?_⟩,obs P s rfl live code⟩
  intro l b
  exact (ret.frame l (writeSet_out (by unfold stop at b; omega) (.inr b))).trans (tail l b)

#print axioms gate
#print axioms image
#print axioms rate
#print axioms emptyCost
#print axioms first
#print axioms empty_runs
#print axioms empty_placed
#print axioms Empty.no_coins
#print axioms Empty.fees
#print axioms dirty_placed

end CVPRelease.ZeroMarks
