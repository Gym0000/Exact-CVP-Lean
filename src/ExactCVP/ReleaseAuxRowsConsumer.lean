import ExactCVP.ReleaseAuxRowsShared

/-! # Handoff to the direct tree head -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open ForestLoop (Batch Ready cursor)
open FreshForest (Ports Chart Shared args pre prepareTime Out)
open FlagImage (Stage)
open TreeHead (Entry Args)

variable {t : Batch} {b : Ports} {m c j k src F : ℕ} {D : ℤ}
    {X : GramCore.Data m t.n} {y : GramCore.Column m} {q : Request t.d t.r m c}
    {C : LevelReuse.Cache t.n} {P : Program} {s z : State}

/-- Arbitrary ports for the other arrays. Only 155 is rebound. -/
def rebind (b : Ports) (n F : ℕ) : Ports := {b with rows := dst n F}

/-- No hypotheses on the rest of the header or the variance pairs are
needed to establish the chart component. -/
theorem forest (t : Batch) (b : Ports) {q : Request t.d t.r m c}
    {X : GramCore.Data m t.n} (hd : t.d = 0) (level : q.J = t.j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk t.j src F s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let b' := rebind b t.n F
    let f := next t.n c F
    ∃ z k, Execution (cache D X y) q src F P s z k ∧
      z.mem 155 = b'.rows ∧ z.mem 113 = f ∧
      (Guest.Clean F s.mem → Guest.Clean f z.mem) ∧
      (∀ g ≥ f, Chart false t b' q g z.mem) ∧
      (Resident t b' q src F s.mem → f ≤ t.base → Shared false t b' q z.mem) := by
  intro b' f
  obtain ⟨z,k,e⟩ := placed hd level rep full h live site
  exact ⟨z,k,e,e.result.base,e.result.free,e.result.clean,
    fun _ room => e.result.chart hd rfl room,fun r room => e.result.shared hd r rfl room⟩

/-- Any subsequent iteration can consume the shared chart directly
at its actual caller PC. Only the usual iteration invariant is needed. -/
theorem Execution.head {step left : ℕ} {xs : List t.Row} {x : State} {host : Program}
    (e : Execution C q src F P s z k) (resident : Resident t b q src F s.mem)
    (base : b.rows = dst t.n F) (room : next t.n c F ≤ t.base)
    (ready : Ready t z.mem step (left+1) xs x)
    (site : Guest.Placed host x.pc (pre false x.pc)) :
    let a := args t b (cursor x) xs.length (left+1)
    ∃ μ, Stage host x (prepareTime (t := t) false a q x.pc)
      (CVP.Poisson.uniform (Maps (15*t.d) t.r)) (Out false t a q x) μ :=
  FreshForest.execute (e.result.shared e.zero resident base room) ready site

section Entry
variable {d r : ℕ} {a : Args} {x : Request d r m c} {u : Memory}
  {B : LevelReuse.Cache (15*d+r)}

def ports (a : Args) (n : ℕ) : Ports := ⟨a.sums,a.table,dst n a.p,a.qs⟩

def batch (a : Args) (d r c count : ℕ) : Batch :=
  ⟨d,r,a.j,a.k,a.cap,count,next (15*d+r) c a.p⟩

/-- A caller that already supplies the entry arrays meets the auxiliary
obligations by reserving just the new interval for this call. -/
theorem of_entry (h : Entry a x u) (p : Packed B x.hk a.rows a.p u) (count : ℕ) :
    Input B x.hk a.j a.rows a.p u ∧
    Resident (batch a d r c count) (ports a (15*d+r)) x a.rows a.p u := by
  have b := h.fit
  have grow : a.p ≤ next (15*d+r) c a.p := by rw [next_eq]; exact Nat.le_add_right ..
  have g := h.regs
  have valid := h.valid
  exact ⟨⟨p,h.header.draw.level,h.header.draw.free,g.rank,g.rows,g.cut⟩,
    ⟨⟨valid.level,valid.full,valid.positive,valid.original⟩,
      ⟨g.children,g.sums,g.table,g.rank,g.orig,g.rows,g.cut,g.pairs,g.stride⟩,
      b.high.trans grow,b.sumsHigh,b.tableHigh,b.qsHigh,b.sums,b.records,b.pairs,
      h.sums,h.records,h.pairs⟩⟩

/-- A simultaneous witness for all the actual arrays, including the
previous pairs. The surrounding caller words and allocation are arbitrary
at entry. No condition equates this cache with the canonical one. -/
theorem packed_forest {U : GramCore.Data m (15*d+r)} {p : ℕ}
    (hd : d = 0) (rep : Represents U y D x.A x.t)
    (valid : TreeHead.Valid a x) (high : 257 < p) (old : Memory)
    (count pc clock peak : ℕ) (tail : Program) :
    let n := 15*d+r
    let A := TreeHead.packed a x p (c*n+c)
    let t := batch A d r c count
    let b := ports A n
    let P := EndLeaf.Boundary.host pc text tail
    ∃ u, Entry A x u ∧ Input (cache D U y) x.hk A.j A.rows A.p u ∧
      TreeHead.Dirty A old u ∧
      let s := {LinftySVP.Algorithm.init u with pc := pc, time := clock, peak := peak}
      ∃ z k, Execution (cache D U y) x A.rows A.p P s z k ∧
        run P k s = PMF.pure z ∧ z.pc = pc+221 ∧ Shared false t b x z.mem ∧
        z.mem 157 = u 157 ∧ z.mem 158 = u 158 ∧
        WordsAt z.mem b.qs x.base.leaf.problem.widths ∧ z.mem 113 = t.base := by
  intro n A t b P
  have pack := TreeHead.pack a x old high valid (integers (cache D U y) x.hk)
  rw [integers_length] at pack
  obtain ⟨u,h,data,dirty⟩ := pack
  have chart : Packed (cache D U y) x.hk A.rows A.p u :=
    packed_iff.mpr ⟨by simp only [A,TreeHead.packed]; omega,
      by simp only [A,TreeHead.packed,n]; omega, data⟩
  obtain ⟨input,resident⟩ := of_entry h chart count
  refine ⟨u,h,input,dirty,?_⟩
  intro s
  obtain ⟨z,k,e⟩ := placed (s := s) hd valid.level rep valid.full input rfl
    (EndLeaf.Boundary.host_at pc text tail)
  have shared : Shared false t b x z.mem := e.result.shared hd resident rfl le_rfl
  exact ⟨z,k,e,e.paid.returned,e.paid.pc,shared,
    e.result.frame.regs _ (by decide) (by decide) (by decide) (by decide),
    e.result.frame.regs _ (by decide) (by decide) (by decide) (by decide),
    shared.pairs,e.result.free⟩

end Entry

#print axioms rebind
#print axioms ports
#print axioms batch
#print axioms forest
#print axioms Execution.head
#print axioms of_entry
#print axioms packed_forest

end CVPRelease.AuxRows
