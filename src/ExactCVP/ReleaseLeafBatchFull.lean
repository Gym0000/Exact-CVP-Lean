import ExactCVP.ReleaseLeafBatchLoads

/-! The producer and downstream consumer form one returning segment. -/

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

def Job.loadTicks (J : Job d r D c) := scanTicks (J.k * (15*d+r))
def Job.fullTicks (J : Job d r D c) := J.ticks + J.loadTicks
def Job.fullTime (J : Job d r D c) := J.time + J.rate*J.loadTicks

variable {x : Exit (List (Row (15*d+r)))} {μ : PMF (Exit (List (Row (15*d+r))))}

/-- Complete support witness. The scan begins at the actual exit of
the probabilistic segment, after exactly the ticks taken on this path. -/
structure Complete (J : Job d r D c) (P : Program) (s : State)
    (x : Exit (List (Row (15*d+r)))) : Prop where
  path : ∃ y, History J P s y ∧ Result J s y ∧ y.state ∈ (run P y.ticks s).support ∧
    Scan J P (x.value.flatMap vw) y.state x.state ∧
    x.ticks = y.ticks+J.loadTicks ∧ x.value = y.value
  pc : x.state.pc = J.limit
  live : x.state.halted = false
  ready : Ready J J.k 0 x.state.mem
  length : x.value.length = J.k
  data : Stored J 0 x.value x.state.mem
  frame : SameOutside (area J 0 J.k) s.mem x.state.mem
  clock : x.state.time ≤ s.time+J.fullTime

structure Execution (J : Job d r D c) (P : Program) (s : State)
    (μ : PMF (Exit (List (Row (15*d+r))))) : Prop where
  segment : Segment P s J.fullTicks μ
  distribution : μ.map Exit.value = joint J.q J.k
  ends : ∀ x ∈ μ.support, Complete J P s x

theorem execute (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered fullText) s.pc)) :
    ∃ μ, Execution J P s μ := by
  obtain ⟨ν,batch⟩ := walk b h pc live code.first
  obtain ⟨μ,seg,law,post⟩ := append_fixed (n := J.loadTicks) batch.segment
    (fun y z => Scan J P (y.value.flatMap vw) y.state z) (by
      intro y hy
      have res := (batch.path y hy).result b.layout
      have site : At P y.state.pc (fragment ctl (lowered scanText) y.state.pc) := by
        rw [res.pc,← pc,← text_size]
        exact code.second
      obtain ⟨z,a⟩ := consume b.layout res site
      exact ⟨z,a.paid.returned,a⟩)
  refine ⟨μ,seg,law.trans batch.distribution,?_⟩
  intro x hx
  obtain ⟨y,hy,scan,ticks,val⟩ := post x hx
  have hist := batch.path y hy
  have res := hist.result b.layout
  have sub : scanSet ⊆ area J 0 J.k := fun _ h =>
    low_area (by have := (scan_low h).1; omega) (scan_low h).2
  refine ⟨⟨y,hist,res,batch.segment.physical _ hy,val.symm ▸ scan,ticks,val⟩,?_,
    scan.paid.live,scan.keep b.layout res.ready,val ▸ res.length,?_,
    res.frame.trans (scan.paid.frame.mono sub),?_⟩
  · rw [scan.paid.pc,scan_size,res.pc,Job.limit]
  · rw [val]
    exact res.data.frame b.layout fun l hi =>
      scan.paid.frame l (fun h => hi.not_ge (scan_low h).2)
  · exact scan.paid.cost.trans ((Nat.add_le_add_right res.clock _).trans (Nat.add_assoc ..).le)

theorem Execution.law (e : Execution J P s μ) :
    μ.map (fun y => read (15*d+r) y.state.mem) = joint J.q J.k ∧
    μ.map (fun y => flat y.state.mem) = (joint J.q J.k).map (List.flatMap vw) := by
  apply memory_law e.distribution
  intro y hy
  have a := e.ends y hy
  exact ⟨a.ready.header,a.length,a.data.words_zero⟩

/-- This assertion starts from the original entry, so the prefix at
which a word is fetched includes all preceding draws and all branch costs. -/
theorem Complete.loads (a : Complete J P s x) (l : Fin (x.value.flatMap vw).length) :
    ∃ y v, History J P s y ∧ Result J s y ∧ y.value = x.value ∧
      x.ticks = y.ticks + J.loadTicks ∧
      v ∈ (run P (y.ticks+(4+l.val*6)) s).support ∧
      Chunks.indirect v.mem P[v.pc]? =
        some (.read (J.dst+l.val) ((x.value.flatMap vw).get l)) ∧
      x.state ∈ (run P (J.loadTicks-(4+l.val*6)) v).support := by
  obtain ⟨y,hist,res,member,scan,ticks,val⟩ := a.path
  have len : (x.value.flatMap vw).length = J.k * (15*d+r) := by
    rw [PickRow.flat_length,a.length]
  have lt : 4+l.val*6 ≤ J.loadTicks := by
    rw [Job.loadTicks,scanTicks]
    omega
  have whole : x.state ∈ (run P J.loadTicks y.state).support := by
    rw [Job.loadTicks,scan.paid.returned,PMF.mem_support_pure_iff]
  rw [← Nat.add_sub_of_le lt,run_add,PMF.mem_support_bind_iff] at whole
  obtain ⟨v,hv,after⟩ := whole
  exact ⟨y,v,hist,res,val.symm,ticks,by
    rw [run_add,PMF.mem_support_bind_iff]
    exact ⟨_,member,hv⟩,scan.loads l _ hv,after⟩

/-- A support element can always be recovered by actual memory alone. -/
theorem Complete.read (a : Complete J P s x) :
    read (15*d+r) x.state.mem = x.value ∧ flat x.state.mem = x.value.flatMap vw :=
  ⟨a.ready.header.read a.length a.data.words_zero,a.ready.header.flat a.length a.data.words_zero⟩

theorem Complete.cursor (a : Complete J P s x) :
    x.state.mem 219 = (J.stop : ℤ) ∧ x.state.mem 113 = (J.stop : ℤ) ∧
    x.state.mem 101 = 0 ∧ x.state.mem 112 = 0 := by
  obtain ⟨_,_,_,_,scan,_⟩ := a.path
  have endAt := scan.done.ptr
  rw [Nat.sub_zero,PickRow.flat_length,a.length] at endAt
  exact ⟨a.ready.input.destPtr,endAt,a.ready.saved.left,scan.done.left⟩

#print axioms execute
#print axioms Execution.law
#print axioms Complete.loads
#print axioms Complete.read
#print axioms Complete.cursor

end CVPRelease.LeafBatch
