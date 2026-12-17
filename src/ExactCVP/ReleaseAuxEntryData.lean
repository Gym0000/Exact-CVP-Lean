import ExactCVP.ReleaseAuxEntryTables

/-! # The unsplit auxiliary instance

A job describes two adjacent mathematical frames and the original integer
input. Its children have the remaining rank of the later frame. All
projected arrays below are specifications computed from that input.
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

open SpineLaw (Rows reindex goalSq)
open SpineRise (ratio target inputPair targetPair)

structure Job (m n : ℕ) where
  X : Data m n
  y : Column m
  D : ℤ
  A : Basis m n
  t : Fin m → ℚ
  orig : ℕ
  free : ℕ
  child : ℕ
  parent : Frame n
  cur : Frame n
  prior : Fraction
  raw : Fraction
  xs : Rows cur.remaining

variable {m n : ℕ}

namespace Job
variable (j : Job m n)

def margin := target j.prior n j.parent.result.index
def afterCache := LayerCache.next j.free m n j.cur.start
def packedBase := LayerCache.source j.free m j.cur.start
def cacheBase := LayerCache.cacheBase j.free m n j.cur.start
def args := emitArgs n j.cur.cols j.cur.result.index j.afterCache

/-- Keep the shape of the actual forest interface visible in all casts. -/
def rank := 15*0+(j.cur.cols-0)

theorem rank_eq : n-j.cur.start = j.rank := (Nat.zero_add _).symm

theorem residual : j.rank-j.cur.cut = j.cur.remaining :=
  (congrArg (· - j.cur.cut) j.rank_eq.symm).trans j.cur.remaining_eq.symm

theorem cut_le : j.cur.cut ≤ j.rank := j.cur.cut_le.trans_eq j.rank_eq

def rows : Rows (j.rank-j.cur.cut) := reindex j.residual j.xs
def cols : Data m j.rank := CacheLeaf.suffixData j.X j.y j.rank_eq
def basis : Basis m j.rank := CacheLeaf.suffixBasis j.A j.rank_eq
def rhs := LayerCache.rhs j.X j.y j.cur.start
def point := projectOff j.A j.cur.start j.t
def den := scale j.X j.y j.D j.cur.start
def current := cache j.den j.cols j.rhs

theorem rows_length : j.rows.length = j.xs.length := List.length_map _

theorem row_words : j.rows.flatMap vw = j.xs.flatMap vw :=
  SpineLaw.row_words j.residual j.xs

theorem dimensions : j.args.l = j.rank ∧ j.args.d = 0 ∧ j.args.a = j.cur.cols ∧
    j.args.b = 6 ∧ j.args.aux = true ∧ j.args.f = j.afterCache :=
  ⟨j.rank_eq,rfl,rfl,rfl,rfl,rfl⟩

theorem extent : j.free ≤ j.afterCache := by
  rw [afterCache,LayerCache.affine]
  exact Nat.le_add_right ..

theorem cache_end : j.cacheBase + CacheRAM.cells j.rank = j.afterCache := by
  rw [← j.rank_eq]
  rfl

theorem score_end : LayerCache.pivots j.free m n j.cur.start ≤ j.afterCache := by
  obtain ⟨_,_,_,h,t⟩ := LayerCache.order j.free m n j.cur.start
  exact h.trans t.le

end Job

variable {j : Job m n} {v u : Memory} {s : State}

/-- No assumption on the denominator beyond representation. There is no
separation premise between the two read-only inputs, nor a positive child count. -/
structure Valid (j : Job m n) : Prop where
  layout : LayerCache.Layout j.orig j.free m n
  childHigh : 265 ≤ j.child
  childEnd : j.child + j.xs.length*j.cur.remaining ≤ j.free
  rep : Represents j.X j.y j.D j.A j.t
  full : LinearIndependent ℚ j.A.col
  prev : Spine.Context (gsLengthSq j.A) n j.parent
  ctx : Spine.Context (gsLengthSq j.A) n j.cur
  edge : Spine.Follows j.parent j.cur
  previous : ratio j.prior = j.parent.variance
  value : ratio j.raw = j.cur.variance

/-- The original caller bank and two source arrays, independently of
the popped descriptor or any of the scratch registers. -/
structure Sources (j : Job m n) (v : Memory) : Prop where
  dim : v 160 = (m:ℤ)
  rank : v 161 = (n:ℤ)
  base : v 162 = (j.orig:ℤ)
  den : v 163 = j.D
  cursor : v 164 = (j.free:ℤ)
  child : v 167 = (j.child:ℤ)
  count : v 168 = (j.xs.length:ℤ)
  original : GramRAM.Packed v j.orig j.X j.y
  rows : Edge.TableAt v j.child j.xs.get

/-- Only the ten published words of the ascending reader are needed.
In particular the cursor and count in 217 and 218 may have been spilled. -/
structure Record (j : Job m n) (v : Memory) : Prop where
  offset : v 170 = (j.cur.start:ℤ)
  num : v 171 = j.raw.num
  den : v 172 = j.raw.den
  index : v 173 = (j.cur.result.index:ℤ)
  cut : v 174 = (j.cur.cut:ℤ)
  stop : v 175 = if j.cur.result.variance.isSome then 0 else 1
  cols : v 176 = (j.cur.cols:ℤ)
  margin : targetPair v = j.margin
  emit : v 179 = 1

structure Input (j : Job m n) (s : State) : Prop where
  sources : Sources j s.mem
  record : Record j s.mem
  clean : Guest.Clean j.free s.mem
  live : s.halted = false

theorem Input.cache (h : Input j s) :
    LayerCache.Input j.orig j.free j.X j.y j.D j.cur.start s.mem :=
  ⟨h.sources.dim,h.sources.rank,h.sources.base,h.sources.den,h.sources.cursor,
    h.record.offset,h.sources.original⟩

theorem Record.keep (h : Record j v) (same : ∀ i, 170 ≤ i → i < 180 → u i = v i) :
    Record j u := by
  have pair : targetPair u = targetPair v := by
    rw [targetPair,targetPair,same 177 (by decide) (by decide),same 178 (by decide) (by decide)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,pair.trans h.margin,?_⟩
  all_goals rw [same _ (by decide) (by decide)]
  exacts [h.offset,h.num,h.den,h.index,h.cut,h.stop,h.cols,h.emit]

theorem Sources.keep (h : Sources j v) (ok : Valid j)
    (low : ∀ i, 160 ≤ i → i < 170 → u i = v i)
    (high : ∀ i, 257 ≤ i → i < j.free → u i = v i) : Sources j u := by
  have packed : GramRAM.Packed u j.orig j.X j.y := by
    intro a ha i
    have := ok.layout.high
    have endp := ok.layout.stop
    rw [Nat.succ_mul] at endp
    have := Nat.mul_le_mul_right m ha
    exact (high _ (by omega) (by omega)).trans (h.original a ha i)
  have rows : Edge.TableAt u j.child j.xs.get := by
    intro i a
    have := ok.childHigh
    have := ok.childEnd
    have := Edge.flat_bound i a
    exact (high _ (by omega) (by omega)).trans (h.rows i a)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,packed,rows⟩
  all_goals rw [low _ (by decide) (by decide)]
  exacts [h.dim,h.rank,h.base,h.den,h.cursor,h.child,h.count]

theorem table_reindex {ch k l : ℕ} (e : k = l) {xs : Rows l} (h : Edge.TableAt v ch xs.get) :
    Edge.TableAt v ch (reindex e xs).get := by
  subst k
  rw [SpineLaw.reindex_self]
  exact h

namespace Valid
variable (ok : Valid j)
include ok

theorem positive : 0 < n := ok.edge.removes.trans_le (j.cur.cut_le.trans ok.ctx.budget)

theorem args : j.args.Valid := ForestArgs.emit_valid ok.positive

theorem projected : Represents j.cols j.rhs j.den j.basis j.point ∧
    LinearIndependent ℚ j.basis.col :=
  CacheLeaf.suffix ok.rep ok.full ok.ctx.bounded j.rank_eq

theorem layout_at :
    WindowTable.Layout j.packedBase j.child j.afterCache m j.rank j.cur.cut j.rows.length := by
  have high := ok.layout.front
  have h := j.extent
  obtain ⟨_,b,c,_,_⟩ := LayerCache.order j.free m n j.cur.start
  have endp := j.score_end
  refine ⟨by unfold Job.packedBase LayerCache.source; omega,
    by have := ok.childHigh; omega,?_,?_⟩
  · rw [← j.rank_eq,Job.packedBase,LayerCache.suffix_end j.free m ok.ctx.bounded]
    exact b.trans (c.trans endp)
  · rw [j.rows_length,j.residual]
    exact ok.childEnd.trans h

theorem context : LayerTables.Context j.args j.raw j.cacheBase j.rows.length m j.cur.cut := by
  have high := ok.layout.front
  obtain ⟨a,b,c,d,_⟩ := LayerCache.order j.free m n j.cur.start
  exact ⟨j.cut_le,high.trans j.extent,by unfold Job.cacheBase;omega,j.cache_end.le⟩

end Valid

def plan (ok : Valid j) :=
  LayerTables.plan j.args j.raw j.cacheBase j.rows.length m j.cur.cut ok.context

def ports (ok : Valid j) :=
  LayerTables.ports j.args j.raw j.cacheBase j.rows.length m j.cur.cut ok.context

#print axioms Job.args
#print axioms Job.rows
#print axioms Job.current
#print axioms Valid.context
#print axioms Valid.projected
#print axioms table_reindex

end CVPRelease.AuxEntry
