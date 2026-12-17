import ExactCVP.ReleaseAuxRateWalk

/-! # Connecting the shared rows and the eight-word initializer

The incoming cursor is the first free word returned by LayerTables.
Its earlier history is not charged here. No intermediate state, table
validity at the forest entry, or fresh scratch bank is assumed.
-/

namespace CVPRelease.AuxRate
open CVP
open LinftySVP.Algorithm (State Program Memory)
open ForestArgs (emitArgs)
open LayerTables (Context Finished plan)
open FlagImage (Local)
open PickScan (Fraction)
open AuxChart (rank)

/-- Existing programs with their original offsets. -/
def program (pc : ℕ) : Program :=
  AuxChart.program pc ++ (AuxPublish.program (pc+223) ++ AuxWalk.program (pc+271))

theorem length (pc : ℕ) : (program pc).length = 3931 := by
  rw [program,List.length_append,List.length_append,AuxChart.length,AuxPublish.length,AuxWalk.length]

structure Layer (a : Frame) where
  F : ℕ
  G : ℕ
  p : Fraction
  ctx : Context (emitArgs a.n a.l a.i F) p G a.xs.length a.m a.k

variable {a : Frame} {v u z : State} {P : Program}

def Layer.ports (w : Layer a) :=
  AuxPublish.ports a.n a.l a.i w.F w.p w.G a.xs.length a.m a.k w.ctx

def Layer.cursor (w : Layer a) :=
  (plan (emitArgs a.n a.l a.i w.F) w.p w.G a.xs.length a.m a.k w.ctx).next

/-- Sources and register values consumed by the publisher. Register
113 and the clean tail are obtained from the conversion itself. -/
structure Descriptor (a : Frame) (s : Memory) : Prop where
  sources : a.D.Sources a.f s
  dim : s 160 = (a.m:ℤ)
  cols : s 176 = (AuxChart.rank a.l:ℤ)
  matrix : s 182 = (a.D.matrix:ℤ)
  target : s 183 = (a.D.target:ℤ)
  original : s 161 = (a.D.c.n₀:ℤ)
  scale : s 181 = a.D.c.e
  num : s 177 = a.D.c.b
  den : s 178 = a.D.c.q
  level : s 173 = (a.i:ℤ)

structure Entry (w : Layer a) (v : State) : Prop where
  finished : ∃ s, Finished (emitArgs a.n a.l a.i w.F) a.X a.y a.z a.k w.G a.xs w.p a.Q w.ctx s v
  addr : w.cursor = a.f
  desc : Descriptor a v.mem
  original : a.D.c.n₀ = a.n
  rank : 0 < a.n
  index : a.i = (Projector.step a.A a.Q a.n).index
  rep : GramRebase.Represents a.X a.y a.z a.A a.t
  full : LinearIndependent ℚ a.A.col
  pos : 0 < a.Q
  value : (w.p.num:ℚ)/w.p.den = a.Q
  live : v.halted = false
  pc : v.pc = a.pc

variable {w : Layer a}

abbrev Converted (a : Frame) (v u : State) :=
  AuxChart.Done a.A a.t a.hk a.f v u

theorem Descriptor.after (d : Descriptor a v.mem) (c : Converted a v u) :
    AuxPublish.Args a.D a.next a.i u.mem := by
  have le : a.f ≤ a.next := by rw [Frame.next,AuxRows.next_eq]; exact Nat.le_add_right ..
  have src := d.sources.keep (v := u.mem) c.earlier
  refine ⟨⟨src.matrixHigh,src.targetHigh,src.matrixEnd.trans le,src.targetEnd.trans le,
    src.matrix,src.target⟩, c.clean, c.chart.free, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [c.bank _ (by decide) (by decide) (by decide)]
  exacts [d.dim,d.cols,d.matrix,d.target,d.original,d.scale,d.num,d.den,d.level]

theorem Entry.count (e : Entry w v) (c : Converted a v u) : u.mem 150 = (a.xs.length:ℤ) := by
  obtain ⟨_,out⟩ := e.finished
  exact (c.bank _ (by decide) (by decide) (by decide)).trans out.keep.2.2

theorem Entry.chart (e : Entry w v) (site : Guest.Placed P a.pc (AuxChart.program a.pc)) :
    ∃ u, Local P v u a.chart ∧ u.pc = a.pc+223 ∧ Converted a v u := by
  obtain ⟨_,out⟩ := e.finished
  rw [← e.pc] at site
  obtain ⟨u,run,pc,done⟩ := AuxChart.execute out e.rep e.full e.live site
  change AuxChart.Done a.A a.t a.hk w.cursor v u at done
  change Local P v u (AuxChart.cost a.X a.y a.z a.hk w.cursor v.pc) at run
  rw [e.addr] at done run
  rw [e.pc] at run pc
  exact ⟨u,run,pc,done⟩

theorem Entry.start (e : Entry w v) (c : Converted a v u)
    (pub : AuxPublish.Published a.D a.next a.i u z)
    (live : z.halted = false) (pc : z.pc = a.pc+271) : Start a w.ports z := by
  refine ⟨e.rank,e.index,?_,pub.clean,
    (pub.kept.stable _ (by decide) (by decide)).trans (e.count c),?_,pub.saved,live,pc⟩
  · have input := pub.input
    rw [e.original, show AuxChart.rank a.l = a.l from a.rank_eq] at input
    exact input
  intro ne
  obtain ⟨_,out⟩ := e.finished
  have chart : AuxChart.Done a.A a.t a.hk w.cursor v u := e.addr.symm ▸ c
  have bound : a.next = AuxRows.next (AuxChart.rank a.l) a.k w.cursor := by rw [e.addr]; rfl
  have shared := AuxPublish.shared out chart bound pub e.rep e.full e.pos e.value e.rank ne
  let x := emitArgs a.n a.l a.i w.F
  change FreshForest.Shared false a.batch w.ports
    (TreeHead.reader a.A a.hk a.t a.Q a.n a.i x.j a.xs ne) z.mem at shared
  have depth : x.j = Forest.depth a.A a.Q a.n := by
    simp only [x,emitArgs,ForestArgs.Args.j,ForestArgs.Args.levels,ForestArgs.Args.ell,
      Forest.depth,e.index]
  rw [depth,e.index] at shared
  exact shared

theorem prefix_run (e : Entry w v) (site : Guest.Placed P a.pc (program a.pc)) :
    ∃ u z, Local P v z (a.chart+a.publish) ∧ Converted a v u ∧
      AuxPublish.Published a.D a.next a.i u z ∧ Start a w.ports z ∧
      Guest.Placed P z.pc (AuxWalk.program z.pc) := by
  unfold program at site
  obtain ⟨u,r,pc,c⟩ := e.chart (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [AuxChart.length] at more
  have put := Compile.placed_left more
  rw [← pc] at put
  obtain ⟨z,mv,after,pub⟩ := AuxPublish.execute (e.desc.after c) r.live put
  rw [pc,e.count c] at mv
  have loc : z.pc = a.pc+271 := by rw [after,pc]
  have rest := Compile.placed_right more
  rw [AuxPublish.length] at rest
  refine ⟨u,z,r.join mv,c,pub,e.start c pub mv.live loc,?_⟩
  rw [loc]
  exact rest

#print axioms program
#print axioms length
#print axioms Entry.start
#print axioms prefix_run

end CVPRelease.AuxRate
