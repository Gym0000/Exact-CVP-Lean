import ExactCVP.ReleaseIssuedClipFlow

/-! # One guest, its parsed reply and its physical clipped return -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Program State bits run WellFormed EveryExecution)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Call Plan)
open QueryRAM (inputBits)
open CVPRelease.Flow (Exit Segment)
open Simulation (Mark)

variable {m n b q r p z o u T : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Coeff n))}
  {y : Exit Mark} {v : Exit (Coeff n)} {c : Call m n}

noncomputable def cost (p pc sz u T : ℕ) (e : ℤ) (X : Mat m n) (c : Call m n) :=
  price p pc sz m n (inputBits e X c.change) (bits c.multiplier) (length c) u T

noncomputable def ticks (u T : ℕ) (e : ℤ) (X : Mat m n) (c : Call m n) :=
  Issued.ticks m n (inputBits e X c.change) (length c) T + budget (payloadWidth e X c) m n u

theorem ticks_le_cost {pc sz : ℕ} :
    ticks u T e X c ≤ cost p pc sz u T e X c :=
  Nat.add_le_add (Issued.ticks_le_price ..) budget_le_fee

/-- Relation between a marked issued exit and its physical continuation.
The value is observed via register 214, and the input via registers 2 and 13. -/
structure Visit (H : Program) (b q p z o u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (c : Call m n) (y : Exit Mark) (v : Exit (Coeff n)) : Prop where
  resident : v.value = output n v.state.mem
  answer : v.value = value A u c (Issued.read n y.state.mem)
  path : ∃ k, v.ticks = y.ticks + k ∧
    Tail H y.state v.state b q p z o u (payloadWidth e X c) e A X c (Issued.read n y.state.mem) k

/-- The same issued distribution underlies both the guest law and the
postprocessed segment. The coupling covers every mark, including rejection. -/
structure Run (H S : Program) (s : State) (b q r p z o u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (c : Call m n) (T : ℕ) (μ : PMF (Exit Mark))
    (ν : PMF (Exit (Coeff n))) : Prop where
  layout : Layout b q r p z o m n
  reserve : Reserved m b z u o e s.mem
  represents : QueryRAM.Represents X e A
  placed : At H s.pc (program s.pc S)
  issued : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ
  physical : Segment H s (ticks u T e X c) ν
  law : ν.map Exit.value = (Decode.kernel S (svpBits c.query) T n).map (value A u c)
  coupled : ∃ g, ν = μ.map g ∧ ∀ y ∈ μ.support, Visit H b q p z o u e X A c y (g y)

/-- No probability or correctness hypothesis on the guest is added at
this junction. The only initial data beyond Issued are layout and reserve. -/
theorem join (h : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ)
    (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (rep : QueryRAM.Represents X e A) (site : At H s.pc (program s.pc S)) :
    ∃ ν, Run H S s b q r p z o u e X A c T μ ν := by
  let w := payloadWidth e X c
  let R := fun (x : Exit (Option (Coeff n))) v k =>
    Tail H x.state v b q p z o u w e A X c x.value k
  obtain ⟨seg,law⟩ := h.registerLaw
  have next (x : Exit (Option (Coeff n))) (hx : x ∈ (μ.map (Issued.readExit n)).support) :
      ∃ v k, run H k x.state = PMF.pure v ∧ k ≤ budget w m n u ∧
        output n v.mem = value A u c x.value ∧ R x v k := by
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨v,k,tail⟩ := placed_exit h hy lay reserve rep site
    exact ⟨v,k,tail.paid.law,tail.paid.steps,tail.output_eq,tail⟩
  obtain ⟨g,physical,distribution,valid⟩ :=
    Flow.postprocess seg (fun v => output n v.mem) (value A u c) R next
  rw [law] at distribution
  refine ⟨_,lay,reserve,rep,site,h,physical,distribution,g ∘ Issued.readExit n,PMF.map_comp ..,?_⟩
  intro y hy
  obtain ⟨resident,answer,path⟩ := valid (Issued.readExit n y)
    ((PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩)
  exact ⟨resident,answer,path⟩

/-- The guest need only satisfy execution bounds for this one wire.
The rank bound on the wire implies the capacity bound used by the join. -/
theorem total (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (entry : Issued.Entry b q r p e c.multiplier X c.change s.mem)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (query : c.query = Rect.computeQuery A c.change) (hn : 0 < n) (fit : n ≤ length c)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (program s.pc S))
    (bounds : EveryExecution S (svpBits c.query) (T+1) T T (fun _ => True)) :
    ∃ μ ν, Run H S s b q r p z o u e X A c T μ ν := by
  unfold length at fit
  rw [query] at fit bounds
  obtain ⟨μ,h⟩ := Issued.total lay.toLayout entry pos rep hn fit live well site.left bounds
  rw [← query] at h
  exact ⟨μ,join h lay reserve rep site⟩

namespace Run
variable (h : Run H S s b q r p z o u e X A c T μ ν)
include h

theorem priced : Segment H s (cost p s.pc S.length u T e X c) ν :=
  h.physical.weaken ticks_le_cost

theorem resume {N : ℕ} (enough : ticks u T e X c ≤ N) :
    run H N s = ν.bind (fun v => run H (N-v.ticks) v.state) :=
  h.physical.resume _ enough

theorem visit (hv : v ∈ ν.support) :
    ∃ y ∈ μ.support, Visit H b q p z o u e X A c y v := by
  obtain ⟨g,rfl,valid⟩ := h.coupled
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  exact ⟨y,hy,valid y hy⟩

theorem continues (hy : y ∈ μ.support) :
    ∃ v ∈ ν.support, Visit H b q p z o u e X A c y v := by
  obtain ⟨g,rfl,valid⟩ := h.coupled
  exact ⟨g y,(PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩,valid y hy⟩

/-- This law reads the final physical memory directly. -/
theorem memoryLaw :
    ν.map (fun v => output n v.state.mem) =
      (Decode.kernel S (svpBits c.query) T n).map
        (fun reply => Moves.clip A u ((Plan.ask c).finish reply)) := by
  refine Eq.trans (Flow.map_on ?_) h.law
  intro v hv
  obtain ⟨_,_,visit⟩ := h.visit hv
  exact visit.resident.symm

end Run

end CVPRelease.IssuedClip
