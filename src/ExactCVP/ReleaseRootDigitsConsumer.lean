import ExactCVP.ReleaseRootDigitsFuel

/-!
# From the published raw rows to a placed list call

The readback supplies the rows in order. Installation of the list ports
is a separate premise of the physical theorem. Its certificate retains
the actual linked calls and the arbitrary original contents of scratch.
-/

namespace CVPRelease.RootDigits

open LinftySVP.Algorithm (State Program)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (block)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open CVPRelease.Flow (Exit)
open Spec (Basis Coeff)
open FuelRate (Call)

variable {m n d r a R W V Y U N : ℕ} {A : Basis m (15*d+r)} {t : Fin m → ℚ} {Q : ℚ}
    {xs : Child A Q n} {c : Call} {P : Program} {s : State}

/-- The rows and count are read from the very same supported state.
Widths also pass directly to any auxiliary score bank of this rank. -/
theorem readback_price {α : Type} {μ : PMF (Exit α)} {e : Exit α}
    (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (eq : μ.map (fun y => AppendRoots.readback (15*d+r) y.state.mem) =
      Forest.forest A t Q RecPlan.fair n a R xs) (he : e ∈ μ.support)
    (plan : CorrSpace.Plan) (us : List (Coeff (15*d+r))) (p x y : ℕ) (num den : ℤ) (pc : ℕ) :
    let zs := AppendRoots.readback (15*d+r) e.state.mem
    let call : Call := ⟨m,15*d+r,plan,A,t,us,zs,p,a,d,x,y,num,den,pc⟩
    let B := Y + increment m (15*d+r) n W V (Forest.depth A Q n+1)
    Resident (15*d+r) B e.state.mem ∧ Priced call (rootCount n d a R) B ∧
      ∀ {p'}, ∀ D : AuxFinish.Problem p' (15*d+r), D.width zs ≤ AuxFinish.commonWidth D B := by
  have price := forest_price full ha ht pos hv hn hy (readback_mem eq he) plan us p x y num den pc
  exact ⟨resident price.roots, price, fun D => price.roots.data D⟩

/-- Actual Text certificates on the path paid by the substituted bound.
The correction batch between the third suffix fragment and the final
fragment runs on the same host. Its ticks are counted once. -/
theorem Priced.linked (h : Priced c N U) (load : FuelRate.Ready c s)
    (here : Guest.Placed P s.pc (ListFuel.program s.pc)) :
    let d := c.tail
    let w := fuelBits c N U + FuelRate.correctionCap c
    ∃ (v u x y a b t z : State) (i k j : ℕ),
      let ticks := i + (5 + FinishRate.ticks d k j)
      FuelRate.Return c P s z ticks w (fuelCost c N U) ∧
      LinftySVP.Algorithm.run P ticks s = PMF.pure z ∧ DenomRAM.Billed P s z ticks ∧
      ticks ≤ z.time-s.time ∧ z.time-s.time ≤ c.price ∧ c.price ≤ fuelCost c N U ∧
      WritePrefix P s ticks (FuelRate.footprint c) ∧ SameOutside (FuelRate.footprint c) s.mem z.mem ∧
      TrimRAM.readRows c.n z.mem = c.result ∧ Rows (resultBits c U) c.result ∧
      FuelRate.Front c P s v u i ∧ FinishRate.Path d P u x y a b t z k j ∧
      Runs (CorrFuel.window c.m c.n (Grid.entryBits c.A) c.p c.d.size (c.x.size+c.y.size))
        CorrFuel.text s.mem i CorrFuel.writes
        (fun q => q = v.mem ∧ CorrFuel.Result c.A c.d c.scale q) ∧
      Runs (ScheduleRAM.window c.portBits) (block ListFuel.ops) v.mem 5 ListFuel.writes
        (fun q => q = u.mem) ∧
      PrefixIn CorrFuel.text s.mem i CorrFuel.writes ∧
      PrefixIn (block ListFuel.ops) v.mem 5 ListFuel.writes ∧
      SameOutside CorrFuel.writes s.mem v.mem ∧ SameOutside ListFuel.writes v.mem u.mem ∧
      Runs (CorrSpace.window d.p d.A d.t d.us d.R) CorrSpace.spaceText u.mem
        (CorrSpace.ticks d.m d.n d.K) (CorrSpace.writes d.p d.m d.n d.K d.R)
        (CorrSpace.Result d.p d.A d.t d.us d.raw) ∧
      Runs (ScheduleRAM.window d.stop.size) (block CorrectionLoop.save) x.mem 2 {20,135}
        (fun q => q = y.mem) ∧
      Runs (CorrPass.prepWindow d.cfg d.m d.R) CorrPass.prepText y.mem (CorrPass.prepTicks d.n)
        (CorrPass.prepWrites d.cfg (d.K+1) d.n) (fun q => q = b.mem) ∧
      LinftySVP.Algorithm.run P k b = PMF.pure t ∧
      Runs (CleanSetup.arena d.desc d.survivors.length d.m d.n t.mem) CleanSetup.text t.mem
        (CleanSetup.ticks d.desc d.survivors.length d.m d.n) d.lastWrites
        (fun q => q = z.mem ∧ CleanSetup.Output d.desc d.survivors.length
          (CleanSetup.answer d.desc d.A d.t d.survivors) q) ∧
      PrefixIn CorrSpace.spaceText u.mem (CorrSpace.ticks d.m d.n d.K)
        (CorrSpace.writes d.p d.m d.n d.K d.R) ∧
      PrefixIn (block CorrectionLoop.save) x.mem 2 {20,135} ∧
      PrefixIn CorrPass.prepText y.mem (CorrPass.prepTicks d.n) (CorrPass.prepWrites d.cfg (d.K+1) d.n) ∧
      PrefixIn CleanSetup.text t.mem j d.lastWrites := by
  intro d w
  obtain ⟨z, ticks, paid, _, _, _, _, _, _, _⟩ := h.run load here
  obtain ⟨v, u, i, last, path, rfl⟩ := paid.path.stages
  obtain ⟨x, y, a, b, t, k, j, tail, rfl⟩ := path.last.stages
  obtain ⟨first, copy⟩ := path.first.library
  obtain ⟨pre, post, left, right⟩ := path.first.prefixes
  obtain ⟨alloc, save, prep, loop, clean⟩ := tail.library
  exact ⟨v,u,x,y,a,b,t,z,i,k,j,paid,paid.path.law,paid.path.bill,paid.path.price.1,
    paid.path.price.2,h.price,paid.path.writes,paid.path.frame,paid.path.out.rows,h.result,
    path.first,tail,first,copy,pre,post,left,right,alloc,save,prep,loop,clean,tail.prefixes⟩

#print axioms CorrFuel.text
#print axioms ListFuel.ops
#print axioms CorrSpace.spaceText
#print axioms CorrectionLoop.save
#print axioms CorrPass.prepText
#print axioms CleanSetup.text
#print axioms readback_price
#print axioms Priced.linked

end CVPRelease.RootDigits
