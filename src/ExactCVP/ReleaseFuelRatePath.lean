import ExactCVP.ReleaseFuelRateCore

/-! # The raw entry and the two breakpoints before ListReturn -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (State Memory Program run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered (block)
open RSA.RAM.Lib (WordsAt PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open ScoreRAM (clearedX clearedV)
open Spec (Basis Coeff)

/-- Four old arrays, with their original order and multiplicity. -/
structure Arrays (c : Call) (v : Memory) : Prop where
  matrix : Edge.TableAt v c.plan.matrix (clearedX c.A c.t)
  target : Edge.RowAt v c.plan.target (clearedV c.A c.t)
  moves : CorrBatch.Rows v c.plan.moves c.us
  rows : CorrBatch.Rows v c.plan.roots c.raw

/-- The ordinary entry ports. Neither register 126 nor any word of the
allocation arena is required to have an initial value. -/
structure Loaded (c : Call) (s : State) : Prop where
  grid : CorrFuel.Args c.m c.n c.p c.d c.x c.y s.mem
  high : 258 ≤ c.p
  fields : WordsAt s.mem c.p (Spec.basisFields c.A)
  extras : ListFuel.Extras c.a c.common c.b c.q s.mem
  pointers : s.mem 122 = (c.plan.matrix:ℤ) ∧ s.mem 123 = (c.plan.target:ℤ) ∧
    s.mem 124 = (c.plan.moves:ℤ) ∧ s.mem 125 = (c.K:ℤ) ∧
    s.mem 127 = (c.plan.roots:ℤ) ∧ s.mem 128 = (c.R:ℤ) ∧ s.mem 129 = (c.plan.free:ℤ)
  bounds : CorrSpace.Bounds c.plan c.m c.n c.K c.R
  matrixHigh : 258 ≤ c.plan.matrix
  targetHigh : 258 ≤ c.plan.target
  arrays : Arrays c s.mem
  live : s.halted = false
  pc : c.pc = s.pc

structure Ready (c : Call) (s : State) : Prop extends Loaded c s where
  valid : 0 < c.x ∧ 0 < c.y
  positive : 0 < c.q

variable {c : Call} {s v u z : State} {H : Program} {i k : ℕ}

theorem of_start
    (h : ListFuel.Start c.plan c.A c.t c.us c.raw c.p c.a c.d c.x c.y c.b c.q s)
    (pc : c.pc = s.pc) : Ready c s :=
  ⟨⟨h.grid,h.high,h.fields,h.extras,h.pointers,h.bounds,
    h.matrixHigh,h.targetHigh,⟨h.matrix,h.target,h.moves,h.rows⟩,h.live,pc⟩,h.valid,h.positive⟩

theorem Ready.keep (h : Ready c s) {w : Memory}
    (fr : ∀ a, 256 < a → a < c.plan.free → w a = s.mem a) : Arrays c w := by
  have b := h.bounds
  refine ⟨FlagBank.table h.arrays.matrix h.matrixHigh b.matrixEnd
    (fun j lo => fr j (by omega)),?_,h.arrays.moves.keep ?_,h.arrays.rows.keep ?_⟩
  · intro j
    exact (fr _ (b.target.trans (Nat.le_add_right ..))
      ((Nat.add_lt_add_left j.isLt _).trans_le b.targetEnd)).trans (h.arrays.target j)
  · exact fun j lo hi => fr j (b.moves.trans lo) (hi.trans_le b.movesEnd)
  · exact fun j lo hi => fr j (Nat.le_trans (by decide : 257 ≤ 258) (b.roots.trans lo))
      (hi.trans_le b.rootsEnd)

noncomputable abbrev Call.portBits (c : Call) := ListFuel.width c.a c.common c.b c.q

/-- Actual cap computation, occurrence of the adapter, and entry to the
suffix in the same host, retaining all three physical states. -/
structure Front (c : Call) (H : Program) (s v u : State) (i : ℕ) : Prop where
  ready : Ready c s
  here : Guest.Placed H s.pc (ListFuel.program s.pc)
  compute : CorrFuel.Placed c.A c.p c.d c.x c.y c.scale H s v i
  install : ScheduleRAM.Return H ListFuel.ops c.portBits 5 ListFuel.writes v u
  next : FinishRate.Ready c.tail c.scale u
  site : Guest.Placed H u.pc (ListReturn.program u.pc)

theorem front (h : Ready c s) (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ v u i, Front c H s v u i := by
  have site := here
  unfold ListFuel.program at site
  obtain ⟨v,i,f⟩ := CorrFuel.placed_run (q := c.scale) h.high h.grid h.fields h.valid.2
    rfl h.live (Compile.placed_left site)
  have mid := Compile.placed_right site
  rw [CorrFuel.code_length, ← f.pc] at mid
  have eq (j : ℕ) (lo : 136 ≤ j) (hi : j ≤ 139) : v.mem j = s.mem j :=
    f.paid.frame _ (by rw [CorrFuel.mem_writes]; omega)
  have old := h.extras
  have ports : ListFuel.Extras c.a c.common c.b c.q v.mem :=
    ⟨(eq _ le_rfl (by decide)).trans old.cap, (eq _ (by decide) (by decide)).trans old.multiplier,
     (eq _ (by decide) (by decide)).trans old.numerator, (eq _ (by decide) le_rfl).trans old.denominator⟩
  obtain ⟨u,g,ha,he,hb,hq⟩ := ListFuel.install ports f.paid.live (Compile.placed_left mid)
  have resumeAt : u.pc = s.pc + 107 := by rw [g.next,f.pc]
  have last := Compile.placed_right mid
  rw [show (ScheduleRAM.code (block ListFuel.ops) v.pc).length = 5 from rfl,
    ← g.next, ← resumeAt] at last
  have keep (j : ℕ) (ok : 120 ≤ j ∧ j ≤ 129 ∧ j ≠ 126 ∨ j = 131 ∨ 257 ≤ j) :
      u.mem j = s.mem j :=
    (g.frame j (by simp [ListFuel.writes]; omega)).trans
      (f.paid.frame _ (by rw [CorrFuel.mem_writes]; omega))
  have data : Arrays c u.mem := h.keep fun j lo _ => keep _ (by omega)
  obtain ⟨mx,ty,ms,num,root,count,free⟩ := h.pointers
  have b := h.bounds
  refine ⟨v,u,i,h,here,f,g,?_,last⟩
  refine ⟨⟨?_,?_,data.matrix,data.target,data.moves,data.rows⟩,h.matrixHigh,h.targetHigh,rfl,
    ha,(keep _ (by decide)).trans h.grid.depth,he,hb,hq,h.positive,g.live,?_⟩
  · exact ⟨(keep 120 (by decide)).trans h.grid.rows,(keep 121 (by decide)).trans h.grid.cols,
      (keep 122 (by decide)).trans mx,(keep 123 (by decide)).trans ty,
      (keep 124 (by decide)).trans ms,(keep 125 (by decide)).trans num,
      (g.frame 126 (by decide)).trans f.result.cap,(keep 127 (by decide)).trans root,
      (keep 128 (by decide)).trans count,(keep 129 (by decide)).trans free⟩
  · exact ⟨b.matrix,b.target,b.moves,b.roots,b.matrixEnd,b.targetEnd,b.movesEnd,b.rootsEnd⟩
  · change c.pc+107 = u.pc
    rw [h.pc,resumeAt]

namespace Front
variable (f : Front c H s v u i)
include f

theorem library :
    Runs (CorrFuel.window c.m c.n (Grid.entryBits c.A) c.p c.d.size (c.x.size+c.y.size))
      CorrFuel.text s.mem i CorrFuel.writes
      (fun w => w = v.mem ∧ CorrFuel.Result c.A c.d c.scale w) ∧
    Runs (ScheduleRAM.window c.portBits) (block ListFuel.ops) v.mem 5 ListFuel.writes
      (fun w => w = u.mem) :=
  ⟨⟨v.mem,i,f.compute.paid.path,le_rfl,⟨rfl,f.compute.result⟩,
    f.compute.paid.frame,f.compute.paid.prefixIn⟩, f.install.library⟩

theorem prefixes :
    PrefixIn CorrFuel.text s.mem i CorrFuel.writes ∧
    PrefixIn (block ListFuel.ops) v.mem 5 ListFuel.writes ∧
    SameOutside CorrFuel.writes s.mem v.mem ∧ SameOutside ListFuel.writes v.mem u.mem :=
  ⟨f.compute.paid.prefixIn,f.install.written,f.compute.paid.frame,f.install.frame⟩

theorem ports :
    v.mem 126 = (c.cap : ℤ) ∧ u.mem 126 = (c.cap : ℤ) ∧
    u.mem 130 = (c.a : ℤ) ∧ u.mem 131 = (c.d : ℤ) ∧ u.mem 132 = (c.common : ℤ) ∧
    u.mem 133 = c.b ∧ u.mem 134 = c.q ∧
    u.time = v.time + Clear.blockCharge ListFuel.ops v.mem :=
  ⟨f.compute.result.cap,f.next.entry.args.budget,f.next.allowance,f.next.depth,
    f.next.common,f.next.num,f.next.den,f.install.clock⟩

theorem pc : u.pc = s.pc + 107 := by rw [f.install.next, f.compute.pc]

theorem time : u.time ≤ s.time + c.front := by
  have one := f.compute.time
  have two : u.time ≤ v.time + (ScheduleRAM.budget 5 c.portBits).time := f.install.paid
  rw [Call.front, ListFuel.cost, f.ready.pc, ← Nat.add_assoc]
  exact two.trans (Nat.add_le_add_right one _)

end Front

/-- A single run. The two variable loop counts of the suffix are retained
by FinishRate.Placed.stages. Its Path.library and Path.prefixes expose all
four Text certificates and the linked CorrBatch execution. -/
structure Path (c : Call) (H : Program) (s v u z : State) (i k : ℕ) : Prop where
  first : Front c H s v u i
  last : FinishRate.Placed c.tail c.scale H u z k c.tail.price

theorem path (h : Ready c s) (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ v u z i k, Path c H s v u z i k := by
  obtain ⟨v,u,i,f⟩ := front h here
  obtain ⟨z,k,g⟩ := FinishRate.placed_of_price f.next f.site le_rfl
  exact ⟨v,u,z,i,k,f,g⟩

noncomputable def footprint (c : Call) :=
  CorrFuel.writes ∪ (ListFuel.writes ∪ FinishRate.footprint c.tail)

namespace Path
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib.Compose (writePrefix_append writePrefix_mono)
variable (h : Path c H s v u z i k)
include h

theorem law : run H (i+(5+k)) s = PMF.pure z :=
  (h.first.compute.paid.resume _).trans ((h.first.install.resume _).trans h.last.law)

theorem pc : z.pc = s.pc+790 := by rw [h.last.pc,h.first.pc]

theorem time : z.time ≤ s.time + c.price := by
  rw [c.price_eq, ← Nat.add_assoc]
  exact h.last.elapsed.trans (Nat.add_le_add_right h.first.time _)

theorem writes : WritePrefix H s (i+(5+k)) (footprint c) := by
  apply writePrefix_append h.first.compute.paid.law
    (writePrefix_mono h.first.compute.paid.written Finset.subset_union_left)
  exact writePrefix_append h.first.install.run_eq
    (writePrefix_mono h.first.install.prefix_writes
      (Finset.subset_union_left.trans Finset.subset_union_right))
    (writePrefix_mono h.last.writes (Finset.subset_union_right.trans Finset.subset_union_right))

theorem zone {a : ℕ} (hi : 256 < a) (mem : a ∈ footprint c) :
    c.plan.free ≤ a ∧ a < c.endAt := by
  obtain ⟨_,_,_,_,_,_,_,tail,_⟩ := h.last.stages
  simp only [footprint,Finset.mem_union,CorrFuel.mem_writes,ListFuel.writes,
    Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with early | port | last
  · omega
  · omega
  · exact tail.zone hi last

theorem out : CleanSetup.Output c.tail.desc c.kept.length c.result z.mem := by
  rw [← c.tail_eq]
  exact h.last.out

end Path

#print axioms ListFuel.program
#print axioms ListFuel.length
#print axioms front
#print axioms Front.library
#print axioms Front.prefixes
#print axioms Front.ports
#print axioms path
#print axioms Path.law
#print axioms Path.time
#print axioms Path.writes
#print axioms Path.out

end CVPRelease.FuelRate
