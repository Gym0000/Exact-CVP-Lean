import ExactCVP.ReleaseOrientRateBoundary

/-! # Duplicate rows, zero stride and a compulsory double timeout -/
namespace CVPRelease.OrientRate.Boundary

open CVP.Parameters (Schedule Fits)
open LinftySVP.Algorithm (Program State run)
open OrientFork (Request read)
open OrientFork.Test (load start)
open OrientSwitch.Test (dirty)
open OrientLink (price limit slot width data)
open CVPRelease.Flow (Exit)
open Spec (Coeff)

variable {m n K : ℕ} {r : Request m n} {P Z : Program} {s z : State}
  {T : ℕ → ℕ} {μ : PMF (Exit (Coeff n))} {c : Schedule} {ρ δ : ℝ}

/-- The physical winner word and pointer for a forced pair of failures.
This concerns the full two-order image, including the real spill frame. -/
theorem double_timeout (path : LinkedCall r P Z T K s z μ)
    (big : r.cutoff < r.count) (excess : Meter.limit r.c n < r.u+r.v)
    (u : Exit (Coeff n)) (hu : u ∈ μ.support) :
    u.state.mem 216 = 0 ∧ u.state.mem 225 = u.state.mem 217 + n ∧
    read n u.state.mem = 0 ∧ u.value = 0 ∧ Guest.Clean (u.state.mem 225).toNat u.state.mem := by
  obtain ⟨_,ν,stage,g,cont,eq⟩ := path.dense big
  rw [eq] at hu
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  have mem : e.value ∈ (r.orders Z T).support := by
    rw [← stage.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
  rw [OrientFork.Timeout.orders excess,PMF.mem_support_pure_iff] at mem
  obtain ⟨tag,ptr,top,ans,value,clean⟩ := (cont e he).both_missing mem
  exact ⟨tag,top.trans (congrArg (· + (n:ℤ)) ptr.symm),ans,value,clean⟩

theorem zero_sizes (c : Schedule) (x y F : ℕ) (Z : Program) :
    let d := flat c F x y
    Sizes d 1 (host Z).length (Spec.cvpBits d.B d.t).length (max x y)
      ((host Z).length.size + F.size + 1) := by
  intro d
  have dig : d.inputBits = 0 := flat_width ..
  refine ⟨⟨Nat.zero_le _,le_rfl,dig.le.trans (Nat.zero_le _),?_,?_⟩,?_,?_,?_⟩
  · exact (List.length_replicate ..).le.trans (le_max_left ..)
  · exact (List.length_replicate ..).le.trans (le_max_right ..)
  · change 1 ≤ _; omega
  · omega
  · change F.size ≤ _; omega

/-- Test the reverse charge at both endpoints of the finite range,
including an old cursor of zero. Both lists and the rank may vanish. -/
theorem endpoints (c : Schedule) (x y F : ℕ) (Z : Program) (K : ℕ) :
    let d := flat c F x y
    let w := clockWidth c Z 0 (Spec.cvpBits d.B d.t).length (max x y)
      ((host Z).length.size + F.size + 1)
    let charge := fun f => OrderSide.price (OrderPair.atFree (data d) f) .reverse Z
      (host Z).length K (width d) (OrderPair.right (OrientSwitch.densePC 1) Z)
    let endPtr := OrderPair.cut (data d) (width d)
    let total := OrderPair.secondFee (data d) (host Z) Z K (width d) (OrientSwitch.densePC 1)
    charge 0 ≤ total ∧ charge endPtr ≤ total ∧ total ≤ side c Z K 0 (max x y) w := by
  intro d w charge endPtr total
  exact ⟨OrderPair.upper_bound _ _ _ _ _ _ _ (Nat.zero_le endPtr),
    OrderPair.upper_bound _ _ _ _ _ _ _ (le_refl endPtr),
    (((zero_sizes c x y F Z).widths Z).orders K).2⟩

/-- In either order the lists use the same frontier, have zero magnitude
bits and exceed the quota by exactly one. Every supported execution of
the original image reaches the zero fallback within the scalar bound. -/
theorem overflow (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (x y : ℕ) (order : (x = 1 ∧ y = 512) ∨ (x = 512 ∧ y = 1)) :
    let d := flat c 265 x y
    let a := start (load d dirty)
    let b := (Spec.cvpBits d.B d.t).length
    let w := clockWidth c Z 0 b (max x y) ((host Z).length.size + (265:ℕ).size + 1)
    let cost := bill c Z K 0 (max x y) w
    d.inputBits = 0 ∧ d.cutoff < d.count ∧ d.u+d.v = Meter.limit c 0 + 1 ∧
    ∃ z μ, LinkedCall d (host Z) Z T K a z μ ∧
      ∀ u ∈ μ.support, u.state ∈ (run (host Z) u.ticks a).support ∧ u.ticks ≤ cost ∧
        u.state.time ≤ a.time + cost ∧ (u.state.mem 225).toNat ≤ 265 + room 0 b (max x y) ∧
        u.state.mem 216 = 0 ∧ u.state.mem 225 = u.state.mem 217 ∧
        read 0 u.state.mem = 0 ∧ Guest.Clean (u.state.mem 225).toNat u.state.mem := by
  intro d a b w cost
  have left : d.u = x := List.length_replicate
  have right : d.v = y := List.length_replicate
  have big : d.cutoff < d.count := by
    rw [Request.cutoff,Nat.zero_sub,pow_zero,Request.count,left,right]
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have quota : d.u+d.v = Meter.limit c 0 + 1 := by
    rw [left,right,Meter.limit,Nat.zero_sub]
    change x+y = 512+1
    omega
  have a0 := flat_entry c ((by decide : 0 < 100000).trans_le fit.qmin) x y 265 le_rfl Z
  have sched : Fits d.c ρ δ := fit
  obtain ⟨z,μ,path,_⟩ := OrientLink.routed (s:=a) sched calls rate a0.raw a0.high a0.clean
    a0.live a0.placed
  obtain ⟨space,billed⟩ := bounds Z K (zero_sizes c x y 265 Z)
  refine ⟨flat_width ..,big,quota,z,μ,path,fun u hu => ?_⟩
  have excess : Meter.limit d.c 0 < d.u+d.v := quota.ge
  obtain ⟨tag,ptr,row,_,clean⟩ := double_timeout path big excess u hu
  rw [Nat.cast_zero,add_zero] at ptr
  have stage := path.uniform
  exact ⟨stage.segment.physical u hu,(stage.segment.bounded u hu).trans billed,
    (stage.post u hu).2.trans (Nat.add_le_add_left billed _),
    (OrientLink.cursor path u hu).trans space,tag,ptr,row,clean⟩

#print axioms double_timeout
#print axioms zero_sizes
#print axioms endpoints
#print axioms overflow
end CVPRelease.OrientRate.Boundary
