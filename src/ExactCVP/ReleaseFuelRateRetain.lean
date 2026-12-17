import ExactCVP.ReleaseFuelRateWitness

/-! # Reclaiming unused output slots and retaining distinct returns -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (WordsAt)
open FinishRate (cells)
open Spec (Coeff)
open CorrSpace (Plan)

variable {H Q : Program} {s v u z y : State} {i k j a : ℕ} {c d : Call}

noncomputable def Call.used (c : Call) := c.dest + c.result.length*c.n

theorem Call.used_range (c : Call) : c.plan.free ≤ c.used ∧ c.used ≤ c.endAt :=
  ⟨c.capacity.1.trans (Nat.le_add_right ..),c.capacity.2.1⟩

private def Unchanged (H : Program) (s : State) (k a : ℕ) : Prop :=
  ∀ j ≤ k, ∀ v ∈ (run H j s).support, v.mem a = s.mem a

private theorem unchanged {E : Finset ℕ} (h : WritePrefix H s k E) (away : a ∉ E) :
    Unchanged H s k a := fun j le v hv => h.frame j le v hv a away

private theorem Unchanged.join (h : Unchanged H s i a) (law : run H i s = PMF.pure v)
    (g : Unchanged H v k a) : Unchanged H s (i+k) a := by
  intro j le u hu
  by_cases early : j ≤ i
  · exact h j early u hu
  rw [show j = i+(j-i) by omega,Input.continue_run law] at hu
  exact (g _ (by omega) u hu).trans (h _ le_rfl v (by rw [law]; simp))

private theorem after_selection {p : FinishRate.Call} {x b l r : State}
    (run : FinishRate.Path p H s x b y l r z i k)
    (hi : CleanSetup.dst p.desc p.survivors.length p.n +
      (TrimRAM.readRows p.n z.mem).length*p.n ≤ a) :
    Unchanged H s (FinishRate.ticks p i k) a := by
  let dst := CleanSetup.dst p.desc p.survivors.length p.n
  have top : p.stop ≤ dst := by
    simp only [dst,CleanSetup.dst,CleanSetup.params,CleanSetup.bases,Nat.add_assoc]
    exact Nat.le_add_right ..
  have ge : p.stop ≤ a := top.trans ((Nat.le_add_right ..).trans hi)
  have high : 258 ≤ a := run.entry.bounds.high.trans
    ((((Nat.le_add_right ..).trans (FinishRate.stop_eq ..).ge) : p.p.free ≤ p.stop).trans ge)
  have alloc : Unchanged H s (CorrSpace.ticks p.m p.n p.K) a := by
    apply unchanged run.alloc.writes
    have order := p.p.order p.m p.n p.K p.R
    rw [CorrSpace.mem_writes]
    unfold FinishRate.Call.stop FinishRate.Call.K FinishRate.Call.R at *
    omega
  have save := unchanged run.save.prefix_writes (a := a) (by simp; omega)
  have pass : Unchanged H b (CorrPass.prepTicks p.n+i) a := by
    intro j hj w hw
    exact (run.pass.retained hj hw).moves a
      ((Nat.le_add_right (p.p.table p.m p.n p.K p.R) (p.K*p.n)).trans ge)
  have last : Unchanged H r k a := by
    intro j hj w hw
    by_cases free : p.endAt ≤ a
    · exact run.clean.outside hj hw a (by omega) (.inr free)
    have e : p.endAt = dst+p.survivors.length*p.n := rfl
    rw [run.clean.out.rows] at hi
    change dst + _ ≤ a at hi
    have keep := run.clean.tail hj hw (a-dst) (by omega) (by omega)
    change w.mem (dst+(a-dst)) = r.mem (dst+(a-dst)) at keep
    rwa [Nat.add_sub_of_le (by omega : dst ≤ a)] at keep
  exact alloc.join run.alloc.law (save.join run.save.run_eq (pass.join run.pass.law last))

namespace Placed
variable (h : Placed c H s z k)
include h

/-- All unfilled rows of the final destination are still old at every
prefix, even if the size check rejects all the representatives. -/
theorem unused (ha : c.used ≤ a) (le : j ≤ k) (mem : v ∈ (run H j s).support) :
    v.mem a = s.mem a := by
  have high := (h.ready.bounds.high.trans c.used_range.1).trans ha
  obtain ⟨b,u,i,l,path,rfl⟩ := h.stages
  obtain ⟨w,r,y',m,p,f,t,tail,rfl⟩ := path.last.stages
  have one := unchanged path.first.compute.paid.written (a := a)
    (by rw [CorrFuel.mem_writes]; omega)
  have two := unchanged path.first.install.prefix_writes (a := a) (by simp [ListFuel.writes]; omega)
  have last := after_selection tail (a := a) (by
    change c.dest+(TrimRAM.readRows c.n z.mem).length*c.n ≤ a
    rw [h.out.rows]
    exact ha)
  exact one.join path.first.compute.paid.law (two.join path.first.install.run_eq last) j le v mem

/-- Both possible cursors are clean when the release entry owns a clean
tail. The smaller one is read directly from registers 218 and 41. -/
theorem reclaim (clean : Guest.Clean c.plan.free s.mem) :
    let used := (z.mem 218).toNat + (z.mem 41).toNat*c.n
    used ≤ (z.mem 248).toNat ∧ (z.mem 248).toNat ≤ capacity c ∧
    Guest.Clean used z.mem ∧ Guest.Clean (z.mem 248).toNat z.mem := by
  intro used
  have eq : used = c.used := by
    unfold used
    rw [h.readback.2.1,h.out.count,Int.toNat_natCast,Int.toNat_natCast]
    rfl
  refine ⟨h.readback.2.2.2.2.2.2.2.2.1,h.readback.2.2.2.2.2.2.2.2.2.2,?_,
    h.clean (c.used_range.1.trans c.used_range.2) clean⟩
  rw [eq]
  exact fun a ha => (h.unused ha le_rfl h.member).trans (clean _ (c.used_range.1.trans ha))

/-- The physical guard distinguishes rejection from equality at the cap. -/
theorem gate :
    let r := CleanSetup.rawRows c.tail.desc c.A c.t c.kept
    z.mem 22 = ((2^min (c.a+18*c.d) c.kept.length.size : ℕ) : ℤ) ∧
    z.mem 46 + z.mem 22 = (r.length : ℤ) ∧
    (0 < z.mem 46 ↔ 2^(c.a+18*c.d) < r.length) ∧
    (2^(c.a+18*c.d) < r.length → z.mem 41 = 0 ∧ TrimRAM.readRows c.n z.mem = []) ∧
    (r.length = 2^(c.a+18*c.d) → z.mem 46 = 0 ∧ TrimRAM.readRows c.n z.mem = r) := by
  intro r
  obtain ⟨_,_,_,_,path,_⟩ := h.stages
  obtain ⟨_,_,_,_,_,_,_,tail,_⟩ := path.last.stages
  obtain ⟨power,diff,test⟩ := tail.clean.measure
  exact ⟨power,diff,test,fun overflow => ⟨(tail.clean.overflow overflow).2.1,
    (tail.clean.overflow overflow).2.2.2.1⟩,fun equal =>
      ⟨(tail.clean.equal_cap equal).1,(tail.clean.equal_cap equal).2.2.rows⟩⟩

theorem resident : Edge.TableAt z.mem c.plan.free c.kept.get := by
  obtain ⟨_,_,_,_,path,_⟩ := h.stages
  obtain ⟨_,_,_,_,_,_,_,tail,_⟩ := path.last.stages
  exact (tail.clean.resident le_rfl tail.clean.supported).2.2

/-- A later call may start at the first unused row of the earlier
result. Only the occupied prefix must survive the intervening work. -/
theorem retain (later : Placed d Q u y i) (sep : c.used ≤ d.plan.free)
    (bridge : FlagBank.Before c.used z.mem u.mem) :
    Edge.TableAt y.mem c.dest c.result.get ∧ Edge.TableAt y.mem d.dest d.result.get ∧
      c.dest + c.result.length*c.n ≤ d.dest ∧
      d.dest + d.result.length*d.n ≤ d.endAt ∧
      z.mem 41 = (c.result.length : ℤ) ∧ y.mem 41 = (d.result.length : ℤ) := by
  have low := h.ready.bounds.high.trans c.capacity.1
  exact ⟨FlagBank.table h.out.dense low le_rfl (bridge.seq later.before sep),
    later.out.dense,sep.trans d.capacity.1,d.capacity.2.1,h.out.count,later.out.count⟩

end Placed

#print axioms Placed.unused
#print axioms Placed.reclaim
#print axioms Placed.gate
#print axioms Placed.resident
#print axioms Placed.retain

end CVPRelease.FuelRate
