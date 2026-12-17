import ExactCVP.ReleaseUpdateCache
import ExactCVP.ReleaseSizePass

/-! # The actual descending size pass between two right multiplications -/
namespace CVPRelease.Update
open LinftySVP.Algorithm (Program State)
open FlagLayout (Bases)
open FlagBank (Before)
open FlagImage (Local)
open CVP.Parameters (Schedule HasRate Cost)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open GramRebase (cacheWidth)
open Greedy (Tapes)
open Spec (Basis cvpBits)
open SizePass (pricePoly tickPoly)

variable {m n d p C I : ℕ} {A : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {H : Program} {a b : Bases} {i : Fin n} {s z u : State} {x : Tapes n}

theorem pass_length (pc : ℕ) : (SizePass.passProgram pc).length = 91 := by
  rw [SizePass.passProgram,LinftySVP.Algorithm.Structured.fragment_length,SizePass.pass_size]

def passFee (pc n L C : ℕ) := tickPoly n + pricePoly n (cacheWidth L) C pc

theorem passFee_rate {cap : Cost} (hc : HasRate cap 0) (pc : ℕ) :
    HasRate (fun n L => passFee pc n L (cap n L)) 0 := by
  have addr := (hc.add (const_rate pc)).add (const_rate 7)
  have word₀ := mul_zero_rate (rank_rate.add (const_rate 1))
    ((GramRebase.cache_rate.add rank_rate).add (const_rate 6))
  have word := ((((scale_rate 2 word₀).add rank_rate).add rank_rate).add addr).add (const_rate 2)
  have unit := ((const_rate 1).add (scale_rate 3 addr)).add
    (SvcRate.pow_rate (word.add (const_rate 1)) 2)
  have tick := (((scale_rate 5 (SvcRate.pow_rate rank_rate 3)).add
    (scale_rate 30 (SvcRate.pow_rate rank_rate 2))).add (scale_rate 7 rank_rate)).add (const_rate 12)
  exact tick.add (mul_zero_rate unit tick)

theorem finish_pass (h : Cached c A t x i a b s z) (limit : factorBase b m n ≤ C)
    (here : Guest.Placed H z.pc (SizePass.passProgram z.pc)) :
    let L := (cvpBits A t).length
    ∃ u, Local H z u (passFee z.pc n L C) ∧ u.pc = z.pc+91 ∧
      Second c A t x i a b s u (factorBase b m n) := by
  intro L
  let f := factorBase b m n
  have bound : 258 ≤ b.free := h.current.lay.changeHigh.trans
    ((Nat.le_add_right ..).trans h.current.lay.transformation)
  have left : b.free ≤ cacheBase b m n := Nat.le_add_right ..
  have right : cacheBase b m n + n*n ≤ f := by
    unfold f factorBase cacheBase RawCache.dest CacheRAM.cells
    omega
  have low : b.free ≤ f := left.trans ((Nat.le_add_right ..).trans right)
  have input : SizePass.Input (cacheBase b m n) f (coefficients A t x i) z.mem :=
    ⟨h.rank,h.matrix,h.target,h.values⟩
  obtain ⟨u,exec⟩ := SizePass.pass_paid (bound.trans left) right input h.small h.live here
  have data : f.size ≤ C := (Nat.size_le.mpr Nat.lt_two_pow_self).trans limit
  have price := SizePass.pricePoly_mono (le_refl n) (le_refl (cacheWidth L)) data
    (Nat.size_le.mpr Nat.lt_two_pow_self : z.pc.size ≤ z.pc)
  have mv : Local H z u (passFee z.pc n L C) :=
    ⟨⟨_,exec.ticks.le.trans (Nat.le_add_right ..),exec.run_eq⟩,exec.time.trans
      (Nat.add_le_add_left (price.trans (Nat.le_add_left ..)) _),exec.live⟩
  have keep : Before f z.mem u.mem := fun j lo hi => exec.result.below j (by omega) hi
  have curr := h.current.keep (u:=u.mem) (fun j lo hi => exec.result.bank j lo (by omega))
    (fun j lo hi => keep _ lo (hi.trans_le low))
  exact ⟨u,mv,exec.next,mv.well h.well,exec.live,h.old.seq keep (h.moved.trans low),
    curr,h.moved,low,exec.result.front,exec.result.clean h.clean,exec.result.values⟩

def inner (pc : ℕ) := RawCache.program pc ++ SizePass.passProgram (pc+183)

theorem inner_length (pc : ℕ) : (inner pc).length = 274 := by
  rw [inner,List.length_append,RawCache.program_length,pass_length]

def innerFee (pc n L C : ℕ) := cacheFee pc n L C + passFee (pc+183) n L C

theorem inner_run (full : LinearIndependent ℚ A.col) (h : First c A t x i a s u d)
    (limit : factorBase (MulPhase.next d m n) m n ≤ C)
    (site : Guest.Placed H u.pc (inner u.pc)) :
    let L := (cvpBits A t).length
    let b := MulPhase.next d m n
    ∃ z, Local H u z (innerFee u.pc n L C) ∧ z.pc = u.pc+274 ∧
      Second c A t x i a b s z (factorBase b m n) := by
  intro L b
  have low : b.free ≤ factorBase b m n := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  unfold inner at site
  obtain ⟨v,m1,pc,cached⟩ := materialize full h (low.trans limit) (Compile.placed_left site)
  have pl := Compile.placed_right site
  rw [RawCache.program_length,← pc] at pl
  obtain ⟨z,m2,done,res⟩ := finish_pass cached limit pl
  rw [pc] at m2 done
  exact ⟨z,m1.join m2,done,res⟩

#print axioms inner
#print axioms finish_pass
#print axioms inner_run
end CVPRelease.Update
