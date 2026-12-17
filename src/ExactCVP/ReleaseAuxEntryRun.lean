import ExactCVP.ReleaseAuxEntryFrame

/-! # Positioned composition and a single charged return -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open LinftySVP.Algorithm (run_add)
open PickRow (Charged)

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v u : Memory}
  {s b a z : State} {P : Program}

/-- The three terms use the actual entry PCs, including the relocated
weight and chart code. None of the terms depends on unrelated old RAM. -/
def price (ok : Valid j) (pc : ℕ) :=
  LayerCache.price j.free j.X j.y j.D pc +
    (headerPrice j (pc+316) + tableCost ok (pc+324))

def ticks (j : Job m n) (tableTicks : ℕ) :=
  LayerCache.ticks m n j.cur.start + (8 + tableTicks)

structure TableRun (ok : Valid j) (P : Program) (a z : State) (k : ℕ) : Prop where
  site : At P a.pc (LayerTables.program a.pc)
  paid : ∃ W, Charged W P tablesText a z k (tableCost ok a.pc) (tableCost ok a.pc)
    (tableWrites ok)
  localRun : Local P a z (tableCost ok a.pc)
  finished : Finished ok a z

/-- All three state transitions are witnessed in the given host. -/
structure Split (ok : Valid j) (P : Program) (s b a z : State) (k : ℕ) : Prop where
  cache : CacheRun j P s b
  header : HeaderRun j P b a
  ready : Ready j a
  arrays : TableRun ok P a z k

theorem compose (ok : Valid j) (input : Input j s) (site : At P s.pc (program s.pc)) :
    ∃ b a z k, Split ok P s b a z k := by
  rw [image] at site
  obtain ⟨b,_,all⟩ := LayerCache.placed ok.layout input.cache ok.rep ok.full
    ok.ctx.bounded input.live
  have built := all P site.left
  have pc : b.pc = s.pc + 316 := built.paid.pc
  have more := site.right
  rw [LayerCache.length,← pc] at more
  obtain ⟨a,header,readyA⟩ := setup ok input built more.left
  have loc : a.pc = s.pc + 324 := by rw [header.pc,pc];rfl
  have tail := more.right
  have eq : b.pc + (GramRAM.code installText b.pc).length = a.pc := by
    rw [GramRAM.code_length,header.pc]
  rw [eq,← loc] at tail
  obtain ⟨z,path,out⟩ := readyA.build ok
  have code : At P a.pc (GramRAM.code tablesText a.pc) := by rw [tables_image];exact tail
  obtain ⟨_,k,pay,localRun⟩ := path.placed rfl code
  exact ⟨b,a,z,k,built,header,readyA,tail,⟨_,pay⟩,localRun,out⟩

namespace Split
variable (h : Split ok P s b a z k)
include h

theorem pcs : b.pc = s.pc+316 ∧ a.pc = s.pc+324 ∧ z.pc = s.pc+1082 := by
  obtain ⟨_,pay⟩ := h.arrays.paid
  have pc : b.pc = s.pc+316 := h.cache.paid.pc
  have loc : a.pc = s.pc+324 := by rw [h.header.pc,pc];rfl
  exact ⟨pc,loc,by rw [pay.pc,loc];rfl⟩

theorem returned : run P (ticks j k) s = PMF.pure z := by
  obtain ⟨_,pay⟩ := h.arrays.paid
  rw [ticks,run_add,h.cache.paid.returned,PMF.pure_bind,run_add,h.header.returned,
    PMF.pure_bind,pay.returned]

theorem paid : Paid text s z (writes ok) (price ok s.pc) := by
  obtain ⟨_,pay⟩ := h.arrays.paid
  have first : Paid LayerCache.text s b (LayerCache.writes j.free m n j.cur.start)
      (LayerCache.price j.free j.X j.y j.D s.pc) :=
    ⟨⟨_,_,h.cache.paid.toReturn⟩,h.cache.paid.cost⟩
  have second : Paid installText b a installWrites (headerPrice j b.pc) :=
    ⟨⟨_,_,h.header.toReturn⟩,h.header.cost⟩
  have last : Paid tablesText a z (tableWrites ok) (tableCost ok a.pc) :=
    ⟨⟨_,_,pay.toReturn⟩,pay.cost⟩
  rw [h.pcs.1] at second
  rw [h.pcs.2.1] at last
  exact first.seq (second.seq last)

theorem data : Resident j z.mem ∧ ForestArgs.Input j.args z.mem := by
  obtain ⟨_,pay⟩ := h.arrays.paid
  exact tables_keep ok h.ready pay.frame

end Split

private theorem clock_le {i t : ℕ} (live : z.halted = false)
    (r : run P i s = PMF.pure z) (q : run P t s = PMF.pure z) : i ≤ t := by
  by_contra! lt
  rw [← Nat.add_sub_of_le lt.le,run_add,q,PMF.pure_bind] at r
  have hz : z ∈ (run P (i-t) z).support := by rw [r];simp
  have := PublicCopy.live_ticks hz live
  omega

/-- The witness k counts just the instructions actually taken in the
last subprogram. In particular it permits the zero-child shortcut. -/
structure Execution (ok : Valid j) (P : Program) (s z : State) (k : ℕ) : Prop where
  input : Input j s
  split : ∃ b a, Split ok P s b a z k
  paid : ∃ W, Charged W P text s z (ticks j k) (price ok s.pc) (price ok s.pc) (writes ok)
  localRun : Local P s z (price ok s.pc)

theorem execute (ok : Valid j) (input : Input j s) (site : At P s.pc (program s.pc)) :
    ∃ z k, Execution ok P s z k := by
  obtain ⟨b,a,z,k,h⟩ := compose ok input site
  obtain ⟨w,i,pay,localRun⟩ := h.paid.placed deterministic site
  have eq := Nat.le_antisymm (clock_le pay.live pay.returned h.returned)
    (clock_le pay.live h.returned pay.returned)
  subst i
  exact ⟨z,k,input,⟨b,a,h⟩,⟨w,pay⟩,localRun⟩

namespace Execution
variable (e : Execution ok P s z k)
include e

theorem pc : z.pc = s.pc + 1082 := by
  obtain ⟨_,h⟩ := e.paid
  exact h.pc

theorem returned : run P (ticks j k) s = PMF.pure z := by
  obtain ⟨_,h⟩ := e.paid
  exact h.returned

theorem resume (extra : ℕ) : run P (ticks j k + extra) s = run P extra z := by
  rw [run_add,e.returned,PMF.pure_bind]

theorem during {r : ℕ} (hr : r ≤ ticks j k) {w : State} (hw : w ∈ (run P r s).support) :
    w.halted = false ∧ SameOutside (writes ok) s.mem w.mem ∧ Preserved ok s.mem w.mem := by
  obtain ⟨_,h⟩ := e.paid
  have fr := h.during hr hw
  exact ⟨MatVec.live_prefix h.returned h.live hr hw,fr,preserved ok e.input fr⟩

theorem keep : Preserved ok s.mem z.mem := by
  obtain ⟨_,pay⟩ := e.paid
  exact preserved ok e.input pay.frame

theorem data : Resident j z.mem ∧ ForestArgs.Input j.args z.mem := by
  obtain ⟨_,_,h⟩ := e.split
  exact h.data

theorem finished : ∃ a, Ready j a ∧ Finished ok a z := by
  obtain ⟨_,a,h⟩ := e.split
  exact ⟨a,h.ready,h.arrays.finished⟩

theorem chart : ChartPack.Output (plan ok) j.current z.mem := by
  obtain ⟨_,_,h⟩ := e.finished
  exact h.chart

end Execution

#print axioms price
#print axioms ticks
#print axioms compose
#print axioms execute
#print axioms Execution.during
#print axioms Execution.chart

end CVPRelease.AuxEntry
