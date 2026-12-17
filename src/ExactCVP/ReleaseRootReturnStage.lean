import ExactCVP.ReleaseRootReturnBudget

/-! # Pushing the forest law through the two possible continuations -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

variable {m n H k b pc : ℕ} {P : Program} {s z : State} {v : Memory}
    {t : Batch} {D : Data m t.n} {p : PMF (List t.Row)}
    {μ : PMF (Exit (List t.Row))}

/-- Physical cold readout at the winner pointer. -/
def winner (n : ℕ) (v : Memory) : Coeff n := fun i => v ((v 217).toNat+i.val)

def listBill (D : Data m t.n) (s : State) :=
  D.listFee t.base (cursor s) (AppendRoots.readback t.n s.mem) (s.pc+46)
def pickBill (D : Data m t.n) (s : State) :=
  D.coldFee t.base (cursor s) (AppendRoots.readback t.n s.mem) (s.pc+46)

noncomputable def hotBudget (D : Data m t.n) (H k : ℕ) (μ : PMF (Exit (List t.Row))) :=
  adapterFee (t:=t) D H k + maxBill μ (listBill (t:=t) D)
noncomputable def coldBudget (D : Data m t.n) (H k : ℕ) (μ : PMF (Exit (List t.Row))) :=
  adapterFee (t:=t) D H k + maxBill μ (pickBill (t:=t) D)

/-- The existential cut is an actual supported forest return. -/
structure HotEnd (D : Data m t.n) (H : ℕ) (P : Program) (v : Memory) (pc : ℕ)
    (μ : PMF (Exit (List t.Row))) (out : List t.Row) (z : State) : Prop where
  cut : ∃ y ∈ μ.support, ∃ u,
    Hot D H t.base (cursor y.state) y.value P y.state u z ∧ out = D.out y.value
  next : z.pc = pc+836
  live : z.halted = false
  read : TrimRAM.readRows t.n z.mem = out
  count : z.mem 41 = (out.length:ℤ)
  rows : Edge.TableAt z.mem (z.mem 218).toNat out.get
  tail : Guest.Clean (z.mem 248).toNat z.mem
  high : Kept H v z.mem
  gap : z.mem 257 = v 257
  stored : Stored D H z.mem

structure ColdEnd (D : Data m t.n) (H : ℕ) (P : Program) (v : Memory) (pc : ℕ)
    (μ : PMF (Exit (List t.Row))) (out : t.Row) (z : State) : Prop where
  cut : ∃ y ∈ μ.support, ∃ u l e,
    Cold D H t.base (cursor y.state) y.value P y.state u l e z ∧ out = D.answer y.value
  next : z.pc = pc+986
  live : z.halted = false
  read : winner t.n z.mem = out
  row : Edge.RowAt z.mem (z.mem 217).toNat out
  tail : Guest.Clean (z.mem 225).toNat z.mem
  high : Kept H v z.mem
  gap : z.mem 257 = v 257
  stored : Stored D H z.mem

theorem decoded {α : Type} {q : PMF α} {ν : PMF (Exit α)}
    {post : α → State → Prop} (r : Stage P s b q post ν) (read : State → α)
    (ok : ∀ a z, post a z → read z = a) : ν.map (fun x => read x.state) = q := by
  rw [← r.law,PMF.map,PMF.map]
  exact CVPRelease.Flow.bind_on fun x hx => congrArg PMF.pure (ok _ _ (r.post x hx).1)

theorem final_frame {xs : List t.Row} {u : State}
    (base : H+14 ≤ t.base) (h : Ready t v k 0 xs u)
    (keep : Kept (cursor u) u.mem z.mem) : Kept H v z.mem := by
  have bound : t.base ≤ cursor u := (Nat.le_add_right ..).trans h.low
  exact Kept.seq (fun i lo hi => h.frame.old i lo (by omega)) keep (by omega)

/-- No assumptions on the marginal law or the number of roots. -/
theorem after_hot (stored : Stored D H v) (base : H+14 ≤ t.base)
    (forest : Stage P s b p (AtPC t v k pc 0) μ)
    (site : Guest.Placed P pc (hot pc)) :
    ∃ ν, Stage P s (b + hotBudget (t:=t) D H k μ) (p.map D.out)
      (HotEnd (t:=t) D H P v pc μ) ν ∧
      ν.map (fun e => TrimRAM.readRows t.n e.state.mem) = p.map D.out := by
  suffices ∃ ν, Stage P s (b + hotBudget (t:=t) D H k μ) (p.map D.out)
      (HotEnd (t:=t) D H P v pc μ) ν by
    obtain ⟨ν,r⟩ := this
    exact ⟨ν,r,decoded r (fun u => TrimRAM.readRows t.n u.mem) (fun _ _ h => h.read)⟩
  refine forest.next D.out ?_
  intro y hy ready
  have back := of_ready stored base ready.2
  obtain ⟨u,z,h⟩ := hot_execute back (by rw [ready.1]; exact site)
  have pay := le_maxBill forest.segment (listBill (t:=t) D) y hy
  unfold listBill at pay
  rw [back.read] at pay
  have keep := final_frame base ready.2 h.high
  have real := h.physical
  rw [back.read] at real
  obtain ⟨live,len,_,_,rows,read,tail,_⟩ := real
  exact ⟨z,DirectPick.local_mono h.paid (Nat.add_le_add (adapter_bound D H ready.2) pay),
    ⟨y,hy,u,h,rfl⟩,by rw [h.pc,ready.1],live,read,len,rows,tail,keep,
    keep.gap stored.inputs.high,h.stored⟩

theorem after_cold (stored : Stored D H v) (base : H+14 ≤ t.base)
    (forest : Stage P s b p (AtPC t v k pc 0) μ)
    (site : Guest.Placed P pc (cold pc)) :
    ∃ ν, Stage P s (b + coldBudget (t:=t) D H k μ) (p.map D.answer)
      (ColdEnd (t:=t) D H P v pc μ) ν ∧
      ν.map (fun e => winner t.n e.state.mem) = p.map D.answer := by
  suffices ∃ ν, Stage P s (b + coldBudget (t:=t) D H k μ) (p.map D.answer)
      (ColdEnd (t:=t) D H P v pc μ) ν by
    obtain ⟨ν,r⟩ := this
    exact ⟨ν,r,decoded r (fun u => winner t.n u.mem) (fun _ _ h => h.read)⟩
  refine forest.next D.answer ?_
  intro y hy ready
  have back := of_ready stored base ready.2
  obtain ⟨u,l,e,z,h⟩ := cold_execute back (by rw [ready.1]; exact site)
  have pay := le_maxBill forest.segment (pickBill (t:=t) D) y hy
  unfold pickBill at pay
  rw [back.read] at pay
  have keep := final_frame base ready.2 h.high
  have real := h.physical
  rw [back.read] at real
  obtain ⟨live,_,_,_,row,_,tail,_,_⟩ := real
  exact ⟨z,DirectPick.local_mono h.paid (Nat.add_le_add (adapter_bound D H ready.2) pay),
    ⟨y,hy,u,l,e,h,rfl⟩,by rw [h.pc,ready.1],live,funext row,row,tail,keep,
    keep.gap stored.inputs.high,h.stored⟩

#print axioms after_hot
#print axioms after_cold

end CVPRelease.RootReturn
