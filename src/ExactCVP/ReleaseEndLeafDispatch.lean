import ExactCVP.ReleaseEndLeafEmpty

/-! # One returning fragment for both child lengths -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (run_add init Instr)
variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}
variable {n : ℕ} {s v : State} {P : Program}

/-- A zero-column multiply needs no data allowance beyond addresses. -/
def emptyWindow (dst n : ℕ) : Window := ⟨258,dst+n,0,Nat.le_refl _⟩

def emptyTime (dst n pc : ℕ) :=
  ReverseRAM.charge (ScalarBounds.bits dst + ScalarBounds.bits pc + n + 11) 0 (emptyTicks n)

theorem empty_rate (dst n pc : ℕ) :
    (emptyWindow dst n).unit (pc+(lowered dispatch).size) * emptyTicks n ≤ emptyTime dst n pc := by
  rw [← ReverseRAM.charge_unit,dispatch_size,emptyTime,ScalarBounds.bits_eq_size,
    ScalarBounds.bits_eq_size]
  apply ReverseRAM.charge_mono _ le_rfl
  have size := Setup.size_self n
  have code : Nat.size 565 ≤ 10 := by decide
  change (max (dst+n) (pc+565)).size ≤ dst.size + pc.size + n + 10 + 1
  exact PickRow.size_max (ScalarBounds.size_add (by omega) (by omega))
    (ScalarBounds.size_add (by omega) (by omega))

/-- The entry memory for an empty child has only three specified cells.
In particular even the matrix and tape pointers can be stale. -/
structure EmptyExecution (P : Program) (s v : State) (dst n : ℕ) : Prop where
  paid : PickRow.Charged (emptyWindow dst n) P dispatch s v (emptyTicks n) (emptyTicks n)
    (emptyTime dst n s.pc) (tailWrites dst n)
  output : WordsAt v.mem dst (vw (0 : MatVec.Vec n))
  log : Chunks.Follows P s (emptyLog dst n)
  stores : ∀ j < emptyTicks n, ∀ u ∈ (run P j s).support,
    MatVec.ZeroStore dst n (Chunks.indirect u.mem P[u.pc]?)
  addresses : ∀ j < emptyTicks n, ∀ u ∈ (run P j s).support, ∀ i, P[u.pc]? = some i →
    ∀ l ∈ memoryAddresses u.mem i, l ≤ 256 ∨ l ∈ rg dst n

theorem empty_placed (high : 256 < dst) (zero : s.mem 211 = 0)
    (dim : s.mem 248 = (n : ℤ)) (dest : s.mem 219 = (dst : ℤ))
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered dispatch) s.pc)) :
    ∃ v, EmptyExecution P s v dst n := by
  obtain ⟨m,path,out,obs⟩ := empty_exact (W := emptyWindow dst n) high le_rfl zero dim dest
  obtain ⟨v,mem,f⟩ := PickRow.returning live path.steps path.frame path.writes
  subst m
  have log := obs P s rfl live code
  refine ⟨v, f.charge dispatch_clean le_rfl (empty_rate dst n s.pc) code,
    Edge.rowAt_iff_words.mp out, log, no_load log, ?_⟩
  intro j hj u hu i fetch
  obtain ⟨op, inside, eq⟩ := MatVec.fetch_local path rfl live code j hj u hu
  rw [fetch] at eq
  obtain rfl := Option.some.inj eq
  have access := no_load log j hj u hu
  rw [fetch] at access
  exact MatVec.zero_addresses (MatVec.direct_low _ _ _ inside) access

theorem empty_runs (high : 256 < dst) (zero : m 211 = 0)
    (dim : m 248 = (n : ℤ)) (dest : m 219 = (dst : ℤ)) :
    Runs (emptyWindow dst n) dispatch m (emptyTicks n) (tailWrites dst n)
      (fun z => WordsAt z dst (vw (0 : MatVec.Vec n))) := by
  obtain ⟨_,path,out,_⟩ := empty_exact (W := emptyWindow dst n) high le_rfl zero dim dest
  exact path.runs (Edge.rowAt_iff_words.mp out)

theorem EmptyExecution.read (e : EmptyExecution P s v dst (15*d+r))
    (A : Spec.Basis D (15*d+r)) (hk : k ≤ 15*d+r) (t : Fin D → ℚ) (Q : ℚ) (orig i J : ℕ)
    (M : Maps (15*d) r) (tape : Scalar.Tape (SeriesRows.prepare A hk t Q orig i J []).count) :
    WordsAt v.mem dst (vw ((SeriesRows.prepare A hk t Q orig i J []).read M tape)) := by
  rw [(SeriesRows.empty A hk t Q orig i J).2]
  exact e.output

theorem EmptyExecution.during (e : EmptyExecution P s v dst n)
    {j : ℕ} (hj : j ≤ emptyTicks n) {z : State} (hz : z ∈ (run P j s).support)
    (l : ℕ) (hi : 256 < l) (away : l ∉ rg dst n) : z.mem l = s.mem l := by
  apply e.paid.during hj hz
  rw [tailWrites,Finset.mem_union,regs,mem_rg,MatVec.mem_writes]
  rw [mem_rg] at away
  omega

/-- Add the positive length test to the certified nonempty budget. -/
def dispatchCap (c : Prepared d r D k) (a : Bases) (p dst pc H Y : ℕ) : Adaptive.Charge :=
  let n := 15*d+r
  let L := ScalarBounds.bits c.xs.length
  let count := 1 + steps n c.leaf.p L H Y
  ⟨count,ReverseRAM.charge (addressWidth (baseBits a p dst pc) n c.leaf.p L H)
    (dataWidth n c.leaf.p L H Y (ShearRAM.shearBits c.J)) count⟩

theorem dispatch_rate (hq : 0 < c.Q) (fields : PickRow.Chart c.leaf H)
    (a : Bases) (p dst pc Y : ℕ) :
    (window c a p dst H Y).unit (pc+(lowered dispatch).size) *
      (dispatchCap c a p dst pc H Y).ticks ≤ (dispatchCap c a p dst pc H Y).time := by
  rw [← ReverseRAM.charge_unit]
  exact ReverseRAM.charge_mono (address_le hq fields a p dst pc Y
    (len := (lowered dispatch).size) (by rw [dispatch_size])) le_rfl

/-- In the positive branch the first executed jump lands at offset 41.
The same v is returned by the inner and outer placed certificates. -/
theorem dispatch_placed (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H)
    (h : Input c a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered dispatch) s.pc)) :
    let limit := dispatchCap c a p dst s.pc H Y
    ∃ x y z u v rev, run P 1 s = PMF.pure x ∧ x.pc = s.pc+41 ∧
      Execution P x y z u v c a p dst H Y rev ∧
      PickRow.Charged (window c a p dst H Y) P dispatch s v (1+fuel c rev)
        limit.ticks limit.time (writes a dst (15*d+r) k) ∧
      Output c a p dst H Y v.mem := by
  intro limit
  obtain ⟨head,_,_,yes⟩ := Returning.if_parts code
  change P[s.pc]? = some (.jmpPos 211 (s.pc+(lowered emptyText).size+3)) at head
  have len : s.mem 211 = (c.xs.length : ℤ) := (c.input h.arrays h.tape).len
  have on : 0 < s.mem 211 := by rw [len]; exact_mod_cast c.pos
  let x := testState 211 (s.pc+(lowered emptyText).size+3) s
  have pc : x.pc = s.pc+(lowered emptyText).size+3 := by
    simp [x,LinftySVP.Algorithm.Structured.testState_pc,on]
  have first : run P 1 s = PMF.pure x := test_run live head
  have placedYes : At P x.pc (fragment ctl (lowered text) x.pc) := pc ▸ yes
  obtain ⟨y,z,u,v,rev,e⟩ := placed (s := x) b hq hn hy fields h rfl placedYes
  have size : c.xs.length ≤ (window c a p dst H Y).hi := by
    apply le_trans _ (reader_window c a p dst H Y).1
    simp only [PickRow.Leaf.joinedWindow,PickRow.Leaf.window,PickRow.window,PickRow.high]
    exact le_max_of_le_left (le_max_of_le_left (Nat.le_add_left ..))
  have word : bits (s.mem 211) ≤ ((window c a p dst H Y).env 0).width := by
    rw [len]
    exact address_word size
  have path : Build.Trace (window c a p dst H Y) (writes a dst (15*d+r) k)
      dispatch s.mem v.mem (1+fuel c rev) :=
    Build.Trace.ifPos (r := r[211]) on (b.image H Y).room word
      ⟨e.paid.steps,e.paid.frame,e.paid.written⟩
  obtain ⟨last,_,f⟩ := PickRow.returning live path.steps path.frame path.writes
  have bound : 1+fuel c rev ≤ limit.ticks := Nat.add_le_add_left e.paid.count _
  have pay := f.charge dispatch_clean bound (dispatch_rate hq fields a p dst s.pc Y) code
  have eq : last = v := by
    have actual := pay.returned
    rw [run_add,first,PMF.pure_bind,e.paid.returned] at actual
    exact ExpLoop.same_state actual.symm
  subst last
  exact ⟨x,y,z,u,v,rev,first,pc,e,pay,e.result⟩

theorem dispatch_runs (b : Layout c a p dst) (hq : 0 < c.Q) (hn : 0 < c.nOrig)
    (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H) (h : Input c a p dst m) :
    Runs (window c a p dst H Y) dispatch m
      (1+steps (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length) H Y)
      (writes a dst (15*d+r) k) (Output c a p dst H Y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pay,out⟩ :=
    dispatch_placed (s := init m) b hq hn hy fields h rfl (At.self _)
  exact pay.toReturn.runs pay.count out

#print axioms emptyWindow
#print axioms emptyTime
#print axioms dispatchCap
#print axioms empty_placed
#print axioms empty_runs
#print axioms EmptyExecution.read
#print axioms EmptyExecution.during
#print axioms dispatch_placed
#print axioms dispatch_runs

end CVPRelease.EndLeaf
