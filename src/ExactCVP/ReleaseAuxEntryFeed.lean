import ExactCVP.ReleaseAuxEntryData

/-! # From a fresh reconstruction to the auxiliary Feed

Only persistent arrays and ports are transported. The consumed Gram
temporaries, for example 38 and 214, are not part of the handoff.
-/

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

variable {m n : ℕ} {j : Job m n} {v u : Memory} {s b a z : State} {P : Program}

abbrev Cached (j : Job m n) := LayerCache.Result j.free j.X j.y j.D j.cur.start
abbrev CacheRun (j : Job m n) (P : Program) (s b : State) :=
  LayerCache.Execution P s b j.free j.X j.y j.D j.cur.start

/-- Both column orders, the full target, and the same materialized cache
at the forest's dependent rank. -/
structure Resident (j : Job m n) (v : Memory) : Prop where
  views : LayerCache.Views j.free j.X j.y j.cur.start v
  ports : LayerCache.Ports j.free m n j.cur.start j.den v
  nativeCache : CacheRAM.Materialized j.cacheBase
    (LayerCache.current j.X j.y j.D j.cur.start) v
  packed : GramRAM.Packed v j.packedBase j.cols j.rhs
  cells : CacheRAM.Materialized j.cacheBase j.current v

theorem resident (ok : Valid j) (out : Cached j v) : Resident j v := by
  obtain ⟨_,_,data,cells,_⟩ := out.for_leaf ok.rep ok.full ok.ctx.bounded j.rank_eq
  rw [out.ports.cols,Int.toNat_natCast] at data
  rw [out.ports.dest,Int.toNat_natCast] at cells
  exact ⟨out.views,out.ports,out.materialized,data,cells⟩

theorem Resident.keep (h : Resident j v) (ok : Valid j)
    (low : ∀ i, 180 ≤ i → i ≤ 186 → u i = v i)
    (high : ∀ i, j.free ≤ i → i < j.afterCache → u i = v i) : Resident j u := by
  obtain ⟨a,b,c,d,_⟩ := LayerCache.order j.free m n j.cur.start
  have start : j.free ≤ j.cacheBase := a.trans (b.trans (c.trans d))
  have top := j.cache_end
  have old := h.ports
  have ptr : LayerCache.Ports j.free m n j.cur.start j.den u := by
    constructor <;> rw [low _ (by decide) (by decide)]
    exacts [old.cols,old.den,old.mat,old.vec,old.dest,old.cursor,old.rank]
  refine ⟨h.views.keep ok.ctx.bounded (fun i lo hi => high i lo (hi.trans_le j.score_end)),
    ptr,SpineRAM.cache_keep h.nativeCache (fun i lo hi => high i (start.trans lo) hi),
    ?_,SpineRAM.cache_keep h.cells (fun i lo hi => high i (start.trans lo) (hi.trans_eq top))⟩
  intro r hr i
  have endp : j.packedBase + (j.rank+1)*m ≤ j.afterCache := ok.layout_at.colsEnd
  have lower : j.free ≤ j.packedBase := Nat.le_add_right ..
  rw [Nat.succ_mul] at endp
  have := Nat.mul_le_mul_right m hr
  exact (high _ (by omega) (by omega)).trans (h.packed r hr i)

abbrev Feed (j : Job m n) (s : State) :=
  LayerScale.Feed j.args j.cols j.rhs j.den j.packedBase j.child j.cur.cut j.rows j.raw s

structure Ready (j : Job m n) (s : State) : Prop where
  feed : Feed j s
  resident : Resident j s.mem
  sources : Sources j s.mem
  record : Record j s.mem

theorem ready (ok : Valid j) (source : Sources j v) (frame : Record j v) (data : Resident j v)
    (tail : Guest.Clean j.afterCache v) (input : ForestArgs.Input j.args s.mem)
    (fr : SameOutside installWrites v s.mem) (live : s.halted = false) : Ready j s := by
  have keep (i : ℕ) (lo : 160 ≤ i) : s.mem i = v i :=
    fr i (by rw [installWrites,mem_rg];omega)
  have high := ok.layout.front
  have main := source.keep ok (fun i lo _ => keep i lo) (fun i lo _ => keep i (by omega))
  have current := frame.keep (fun i lo _ => keep i (by omega))
  have stable := data.keep ok (fun i lo _ => keep i (by omega)) (fun i lo _ => keep i (by omega))
  have clean : Guest.Clean j.afterCache s.mem := fun i hi =>
    (keep i (by have := j.extent;omega)).trans (tail i hi)
  have count : s.mem 168 = (j.rows.length:ℤ) := by rw [j.rows_length,main.count]
  exact ⟨⟨ok.args,j.rank_eq,j.cut_le,input,current.num,current.den,main.dim,stable.ports.cols,
    current.cut,count,stable.ports.den,main.child,ok.layout_at,stable.packed,
    table_reindex j.residual main.rows,clean,live⟩,stable,main,current⟩

def headerWindow (j : Job m n) :=
  installWindow n j.cur.cols j.cur.result.index j.afterCache

def headerPrice (j : Job m n) (pc : ℕ) :=
  installPrice n j.cur.cols j.cur.result.index j.afterCache pc

abbrev HeaderRun (j : Job m n) (P : Program) (b a : State) :=
  PickRow.Charged (headerWindow j) P installText b a 8 8 (headerPrice j b.pc) installWrites

/-- The eight writes read the reconstructed rank and cursor without
touching the current record, older rows or the new cache. -/
theorem setup (ok : Valid j) (input : Input j s) (built : CacheRun j P s b)
    (site : At P b.pc (GramRAM.code installText b.pc)) :
    ∃ a, HeaderRun j P b a ∧ Ready j a := by
  have h := LayerCache.preserved ok.layout input.cache (stop:=j.afterCache)
    j.extent built.paid.frame
  have src := input.sources.keep ok (fun i lo hi => h.low i (by omega) (by omega)) h.prior
  have recd := input.record.keep (fun i lo hi => h.low i (by omega) hi)
  have p := built.result.ports
  obtain ⟨a,r,arg⟩ := install src.rank p.rank recd.index p.cursor recd.emit built.paid.live
  have paid : HeaderRun j P b a := r.charge rfl le_rfl le_rfl site
  exact ⟨a,paid,ready ok src recd (resident ok built.result) (h.clean input.clean)
    arg r.frame r.live⟩

abbrev Finished (ok : Valid j) (a z : State) :=
  LayerTables.Finished j.args j.cols j.rhs j.den j.cur.cut j.cacheBase j.rows
    j.raw j.cur.variance ok.context a z

def tableCost (ok : Valid j) (pc : ℕ) :=
  tablesPrice j.args j.raw j.cols j.rhs j.den j.packedBase j.child j.cur.cut
    j.cacheBase j.rows ok.context pc

def tableWrites (ok : Valid j) :=
  tablesWrites (plan ok) j.afterCache m j.rows.length

/-- Both the cache pointer and the materialized cells come from the same
physical state as the Feed. -/
theorem Ready.build (h : Ready j a) (ok : Valid j) :
    ∃ z, Paid tablesText a z (tableWrites ok) (tableCost ok a.pc) ∧ Finished ok a z :=
  tables ok.context h.feed h.resident.ports.dest h.resident.cells
    ok.projected.1 ok.projected.2 ok.ctx.positive ok.value

#print axioms resident
#print axioms Resident.keep
#print axioms ready
#print axioms setup
#print axioms Ready.build

end CVPRelease.AuxEntry
