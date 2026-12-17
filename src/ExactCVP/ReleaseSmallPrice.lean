import ExactCVP.ReleaseSmallCache

/-! # Uniform payments for the entire exceptional arm

The number of leaves is a function of the rank only. The wire length
is left variable, including on every exceptional rank. No numerical
cutoff, or estimate for its magnitude, is used by the program.
-/
namespace CVPRelease.SmallPrice
open CVP.Parameters (Cost HasRate Schedule Fits)
open Spec (Basis cvpBits)
open FlagLayout (Bases)
open MixedRadix (ZeroRate restricted rank_rate)
open Tiny (leafCount)
open SmallCache (width ports)
open SmallDispatch (branchFee skipFee)

def frontier (n L : ℕ) := Update.ceiling n L + TinyFront.increment L n
def port (n L : ℕ) : TinyScan.Ports := ⟨0,0,frontier n L⟩
def space (n L : ℕ) := TinyScan.stop (port n L) n + leafCount n
def tailFee (pc n L : ℕ) := SmallFinish.cost (port n L) L n (width L) (pc+368)
def cost (pc n L : ℕ) :=
  branchFee (pc+5) n + skipFee (pc+541) (space n L) +
    SmallCache.cost n L (Update.ceiling n L) (pc+5) +
    branchFee (pc+368) 1 + skipFee (pc+541) (space n L) + tailFee pc n L

variable {m n L : ℕ} {a : Bases} {c : Schedule} {ρ δ : ℝ} {f : Cost}

theorem bound (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L) :
    TinyFront.d a m n ≤ frontier n L := by
  rw [TinyFront.alloc,frontier,TinyFront.increment,TinyFront.increment]
  gcongr

theorem end_bound (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L) :
    TinyScan.stop (ports a m n) n + leafCount n ≤ space n L := by
  simp only [space,TinyScan.stop,TinyScan.cursor,TinyScan.base,ports,port]
  gcongr
  exact bound hm ha

theorem room (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L) :
    a.free+n ≤ space n L ∧ TinyFront.d a m n+n ≤ space n L := by
  have hi := end_bound hm ha
  have le := (TinyFront.free_le a m n).trans (TinyFront.f_le a m n)
  simp only [TinyScan.stop,TinyScan.cursor,TinyScan.base,ports] at hi
  omega

theorem fee (pc : ℕ) (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L) :
    SmallFinish.cost (ports a m n) m n (width L) (pc+368) ≤ tailFee pc n L := by
  have d := Nat.size_le_size (bound hm ha)
  have z := Nat.size_le_size (Nat.le_of_add_le_add_right (end_bound hm ha))
  have h : (ports a m n).free.size ≤ (port n L).free.size := d
  simp only [tailFee,SmallFinish.cost,TinyScan.charge,TinyScan.tickPrice,
    TinyScan.wordBound,TinyScan.addressWidth,TinyChoose.budget,TinyChoose.perLeaf,Nat.pow_eq]
  gcongr

theorem global (hf : HasRate f 0) : ZeroRate c f := by
  apply HasRate.mono hf
  intro n L
  unfold restricted
  split <;> omega

theorem sized (hf : ZeroRate c f) : ZeroRate c (fun n L => (f n L).size) :=
  hf.mono fun _ _ _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem frontier_rate (hc : Fits c ρ δ) : ZeroRate c frontier := by
  have r := rank_rate hc id
  have l := MixedRadix.length_rate c
  have k := ZeroRate.const c
  exact (global Update.ceiling_rate).add ((((((k 3).mul (r.mul l)).add l).add
    (r.mul r)).add ((k 5).mul r)).add (k 1))

theorem stop_rate (hc : Fits c ρ δ) :
    ZeroRate c (fun n L => TinyScan.stop (port n L) n) :=
  ((frontier_rate hc).add (rank_rate hc id)).add (rank_rate hc (fun n => leafCount n*n))

theorem space_rate (hc : Fits c ρ δ) : ZeroRate c space :=
  (stop_rate hc).add (rank_rate hc leafCount)

theorem tail_rate (hc : Fits c ρ δ) (pc : ℕ) : ZeroRate c (tailFee pc) := by
  have k := ZeroRate.const c
  have r := rank_rate hc (fun n => n)
  have l := MixedRadix.length_rate c
  have w : ZeroRate c (fun _ L => width L) := global (GramRebase.stage_rate.add GramRebase.cache_rate)
  have e := rank_rate hc leafCount
  have s := rank_rate hc (fun n => n*(n+2))
  have t := rank_rate hc (fun n => 1+n*(n+2))
  have d := ((((sized (stop_rate hc)).add (k (pc+368+102).size)).add s).add (k 8))
  have addr := ((((sized (frontier_rate hc)).add (k (pc+368+102).size)).add t).add r).add (k 2)
  have j := (((w.add r).add (k 3)).add r).add (k 6)
  have sw : ZeroRate c (fun n L => TinyScan.width n (width L)) := by
    simp only [TinyScan.width_eq]
    exact t.add ((((k 2).mul ((r.add (k 1)).mul j)).add r).add (k 1))
  have ticket := ((k 1).add ((k 3).mul addr)).add ((((sw.add addr).add (k 2)).add (k 1)).power 2)
  have scan := ((k 1).add e).mul ((rank_rate hc (fun n => 32*(n+1)*(n+1))).mul ticket)
  have base := (l.mul (rank_rate hc (fun n => 10*n+17))).add (k 35)
  have big := (k 4).mul (w.add (r.mul j))
  have frame := ((((big.add ((k 2).mul r)).add l).add d).add (k 6)).power 2
  have per := base.mul (((k 1).add ((k 3).mul d)).add frame)
  exact ((rank_rate hc TinyScan.ticks).add scan).add ((e.mul base).add (e.mul per))

theorem rate (hc : Fits c ρ δ) (pc : ℕ) : ZeroRate c (cost pc) := by
  have k := ZeroRate.const c
  have r := rank_rate hc (fun n => n)
  have l := MixedRadix.length_rate c
  have sp := space_rate hc
  have stage : ZeroRate c (fun _ L => GramRebase.stageWidth L) := global GramRebase.stage_rate
  have enter := ((((((k 2).mul l).add ((k 3).mul r)).add stage).add
    (global Update.ceiling_rate)).add (k (pc+5))).add (k 15)
  have front := (k 1700).mul (enter.power 7)
  have skip : ZeroRate c (fun n L => skipFee (pc+541) (space n L)) :=
    (((k 28).add (((sp.add sp).add (k 12)).power 2)).mul (k 3)).add
      ((k (9+LinftySVP.Algorithm.addressBits (pc+541))).add sp)
  exact (((((rank_rate hc (branchFee (pc+5))).add skip).add front).add
    (k (branchFee (pc+368) 1))).add skip).add (tail_rate hc pc)

#print axioms fee
#print axioms space_rate
#print axioms rate
end CVPRelease.SmallPrice
