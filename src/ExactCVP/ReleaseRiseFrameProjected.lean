import ExactCVP.ReleaseRiseFrameConditional

/-! # A complete conditional emission as one level of the projected recursion -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open Spine (Frame)
open PickScan (Fraction)
open SpineRAM (top)
variable {N d l old : ℕ} {q : Fraction} {fs : List (Frame N)} {hj : j < fs.length}
  {ch : List (Coeff l)}

open CVPBase (gsLengthSq)
open SpineRise (inputPair targetPair ratio arguments)
open RationalChart (projectOff)
open RecPlan (fair)
variable {M : Metadata} {hi : i+1 < fs.length}
  {A : Spec.Basis M.m N} {B pc limit cost : ℕ}

theorem Prior.cache {base : ℕ} {C : LevelReuse.Cache N}
    (keep : Prior F m v) (high : 257 ≤ base) (room : base+CacheRAM.cells N ≤ F)
    (mat : CacheRAM.Materialized base C m) : CacheRAM.Materialized base C v :=
  SpineRAM.cache_keep mat fun _ lo up => keep _ (high.trans lo) (up.trans_le room)

/-- The published frontier, child and both rational scales at the actual
worker entry. In particular the scale for selection is the parent's target. -/
theorem Ascending.projected (start : Ascending M d F old q fs i hi ch m)
    (schedule : SpineRise.Schedule (gsLengthSq A) q fs B) (call : Call F m a) :
    let f := fs[i]'(Nat.lt_of_succ_lt hi)
    let g := fs[i+1]
    let P := Projector.image A f.start
    SpineRise.Emit d B q f g i a ∧ ratio (inputPair a) = g.variance ∧
      ratio (targetPair a) = Pick.qSq f.variance N f.result.index ∧
      arguments a M.d M.a (a 164).toNat = ForestArgs.nextArgs P f.variance g.variance N (F+9) ∧
      a 175 = m 175 ∧ a 179 = 1 ∧ readback l a = ch := by
  intro f g P
  have on := start.at_call call
  have e := on.current.emit schedule
  have args := e.nextArgs (schedule.ctx (Nat.lt_of_succ_lt hi)) (schedule.ctx hi) M.d M.a (F+9)
  rw [e.input] at args
  exact ⟨e,e.input,e.scale,by rw [call.free,Int.toNat_natCast]; exact args,
    call.ports _ (by decide),e.mode,on.child.read⟩

/-- At the public confidence parameter the preceding child stage and
one conditional projected slot produce exactly the next grow law.
The rank and the cut in the type of the child come from the parent search. -/
theorem grow (hi : i+1 < fs.length) (schedule : SpineRise.Schedule (gsLengthSq A) q fs B)
    (site : Guest.Placed H pc (program slot pc)) (target : Fin M.m → ℚ) (steps : ℕ) :
    let f := fs[i]'(Nat.lt_of_succ_lt hi)
    let g := fs[i+1]
    let P := Projector.image A f.start
    let c := (Projector.step P f.variance N).cut.val
    let C := Projector.image P c
    let T := projectOff P c target
    let conf := 6 + Regime.logarithm N
    let law := RecPlan.emit fair C T g.variance (Pick.qSq f.variance N f.result.index) N conf
    let childLaw := RecPlan.grow fair N conf steps C T g.variance
    let ans := RecPlan.grow fair N conf (steps+1) P target f.variance
    ∀ ν, Stage H s cost childLaw (Start M d q fs i hi pc limit w) ν →
      Kernel H slot M d q fs i hi pc r budget ν law →
      ∃ μ, Stage H s (cost + timeBound limit w r budget) ans
          (Complete H slot M d q fs i hi pc ν) μ ∧
        μ.map (fun e => readback (N-f.start-c) e.state.mem) = ans := by
  intro f g P c C T conf law childLaw ans ν first kernel
  obtain ⟨e,he⟩ := ν.support_nonempty
  obtain ⟨_,_,_,entry⟩ := (first.post e he).1.data
  have emit := entry.current.emit schedule
  have eq := emit.grow (schedule.ctx (Nat.lt_of_succ_lt hi)) fair target conf steps
  dsimp only at eq
  rw [emit.input,emit.scale] at eq
  have step : ans = childLaw.bind law := eq
  rw [step]
  exact conditional first site kernel

#print axioms Prior.cache
#print axioms Ascending.projected
#print axioms grow

end CVPRelease.RiseFrame
