import ExactCVP.ReleaseUpdateSuffix
import ExactCVP.ReleaseRawCache

/-! # Moving from the first right product to the actual signed correction cache -/
namespace CVPRelease.Update
open LinftySVP.Algorithm (Program State WellFormed bits)
open FlagLayout (Bases)
open FlagBank (Before Current)
open FlagImage (Local)
open CVP.Parameters (Schedule HasRate Cost)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open GramRebase (rawWidth cacheWidth)
open UpdateRows (intermediate priorChange stepChange width_le)
open Greedy (Tapes replay)
open Spec (Basis cvpBits)
open RawCache (clockBound tickBound)

variable {m n d p C I : ℕ} {A : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {H : Program} {a b : Bases} {i : Fin n} {s z u : State} {x : Tapes n}

def cacheBase (b : Bases) (m n : ℕ) := RawCache.base b.free m n
def factorBase (b : Bases) (m n : ℕ) := RawCache.dest b.free m n
def cacheSpace (n L : ℕ) := (n+1)*L + CacheRAM.cells n

def cacheFee (pc n L C : ℕ) := tickBound L n + clockBound L n (rawWidth L) C pc

theorem cacheSpace_rate : HasRate cacheSpace 0 := by
  have cells := ((mul_zero_rate rank_rate rank_rate).add (scale_rate 3 rank_rate)).add (const_rate 1)
  exact (mul_zero_rate (rank_rate.add (const_rate 1)) length_rate).add cells

theorem cacheFee_rate {cap : Cost} (hc : HasRate cap 0) (pc : ℕ) :
    HasRate (fun n L => cacheFee pc n L (cap n L)) 0 := by
  have r := rank_rate.add (const_rate 1)
  have first := scale_rate 22 (mul_zero_rate (mul_zero_rate rank_rate r)
    (length_rate.add (const_rate 1)))
  have second := scale_rate 18 (mul_zero_rate rank_rate (length_rate.add (const_rate 2)))
  have tick := ((first.add second).add (scale_rate 8 length_rate)).add (const_rate 53)
  have addr := (((hc.add (const_rate pc)).add length_rate).add (scale_rate 2 rank_rate)).add
    (const_rate 9)
  have gram := ((GramRebase.raw_rate.add (mul_zero_rate r r)).add
    (mul_zero_rate r (length_rate.add (scale_rate 2 GramRebase.raw_rate)))).add (const_rate 1)
  have width := (((scale_rate 3 gram).add addr).add (const_rate 2)).add (const_rate 1)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add (mul_zero_rate width width)
  exact tick.add (mul_zero_rate price tick)

theorem cache_le {L : ℕ} (hm : m ≤ L) (b : Bases) (n : ℕ) :
    factorBase b m n ≤ b.free + cacheSpace n L := by
  unfold factorBase RawCache.dest RawCache.base cacheSpace
  rw [← Nat.add_assoc]
  gcongr

def coefficients (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n) :=
  (GramRebase.cache (Twice.inputDen A t) (intermediate t x i A) (GramScale.rhs A t)).entries

structure Cached (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n)
    (a b : Bases) (s z : State) : Prop where
  well : WellFormed z
  live : z.halted = false
  old : Before a.free s.mem z.mem
  current : Current c (cvpBits A t).length (Twice.inputDen A t) b i.val
    (intermediate t x i A) (GramScale.rhs A t) (priorChange x i A) z.mem
  moved : a.free ≤ b.free
  rank : z.mem 230 = (n:ℤ)
  matrix : z.mem 231 = (cacheBase b m n:ℤ)
  target : z.mem 232 = (factorBase b m n:ℤ)
  clean : Guest.Clean (factorBase b m n) z.mem
  values : Edge.TableAt z.mem (cacheBase b m n) (coefficients A t x i)
  small : Edge.FitsTable (cacheWidth (cvpBits A t).length) (coefficients A t x i)

theorem materialize (full : LinearIndependent ℚ A.col) (h : First c A t x i a s u d)
    (limit : (MulPhase.next d m n).free ≤ C) (here : Guest.Placed H u.pc (RawCache.program u.pc)) :
    let L := (cvpBits A t).length
    ∃ z, Local H u z (cacheFee u.pc n L C) ∧ z.pc = u.pc+183 ∧
      Cached c A t x i a (MulPhase.next d m n) s z := by
  intro L
  let r := MulPhase.next d m n
  obtain ⟨v,prod⟩ := h.product
  have low : 258 ≤ d := prod.layout.colsHigh
  have old : d ≤ r.free := by unfold r; rw [MulPhase.end_eq]; omega
  have lay : RawCache.Layout d r.change r.free m n := ⟨low,le_rfl,le_rfl⟩
  have input : RawCache.Input d r.change r.free (Twice.inputDen A t) (intermediate t x i A)
      (GramScale.rhs A t) u.mem :=
    ⟨⟨prod.xBase,prod.uBase,prod.free,prod.keep.rank,prod.keep.rows,prod.keep.den⟩,
      lay,prod.cols,prod.clean⟩
  obtain ⟨_,_,ind,small⟩ := UpdateRows.before t x i full
  obtain ⟨pos,den⟩ := CacheRAM.wire_den A t
  have bound := (InputBounds.length_le_W L).trans ((width_le L).1.trans (width_le L).2)
  obtain ⟨z,run⟩ := RawCache.placed input ind small pos (den.trans bound) prod.live here
  have shape := InputBounds.input full t
  have hm : m ≤ L := shape.rows
  have hp : u.pc.size ≤ u.pc := Nat.size_le.mpr Nat.lt_two_pow_self
  have hf : r.free.size ≤ C := (Nat.size_le.mpr Nat.lt_two_pow_self).trans limit
  have ticks : RawCache.ticks m n ≤ tickBound L n := by
    apply (RawCache.ticks_le m n).trans
    unfold tickBound
    gcongr
  have cost : clockBound m n (rawWidth L) r.free.size u.pc.size ≤
      clockBound L n (rawWidth L) C u.pc := by
    simp only [clockBound,tickBound,RawCache.priceBound,RawCache.wordBound,
      RawCache.addressBound,GramActual.field]
    gcongr
  have mv : Local H u z (cacheFee u.pc n L C) :=
    ⟨⟨_,ticks.trans (Nat.le_add_right ..),run.deterministic⟩,
      run.clock.trans (Nat.add_le_add_left (cost.trans (Nat.le_add_left ..)) _),run.live⟩
  have out := run.result
  have keep : Before a.free s.mem z.mem :=
    fun j lo hi => (out.high j (by omega) (hi.trans_le (h.low.trans old))).trans (h.before j lo hi)
  exact ⟨z,mv,run.next,mv.well prod.well,run.live,keep,
    ⟨prod.layout,out.flag_header prod.keep,out.source,out.transform lay prod.change⟩,
    h.low.trans old,out.rank,out.cache,out.dest,out.clean,out.materialized.entries,
    (UpdateRows.full_cache t x i full).2⟩

#print axioms coefficients
#print axioms cacheFee_rate
#print axioms materialize
end CVPRelease.Update
