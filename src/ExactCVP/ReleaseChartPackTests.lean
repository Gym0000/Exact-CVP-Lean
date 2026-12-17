import ExactCVP.ReleaseChartPackFixture

/-! # Physical boundary cases at arbitrary placements -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

namespace Tests
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)

/-- No high write at any tick, including when there are no columns.
The scalar stride is still computed and published. -/
theorem zero_cut (a : Plan d r 0) (h : Input a C s) :
    Runs (a.window C) text s (99+12*a.rawBits+5*a.shape.exponent) (writes a) (fun u =>
      u 113 = (a.F : ℤ) ∧ u 157 = (a.F : ℤ) ∧ u 212 = 0 ∧ u 213 = 0 ∧
      u 158 = (ScalarBounds.tapeBound 0 a.precision : ℤ) ∧
      ∀ i, 256 < i → u i = s i) := by
  have eq : ticks a C = 99+12*a.rawBits+5*a.shape.exponent := by rw [ticks_eq]; simp
  rw [← eq]
  apply (runs h).result
  intro u fr o
  have n : a.next = a.F := by rw [a.next_eq]; simp
  have q : a.pairs = a.F := by simp [Plan.pairs,Plan.delta,Plan.target]
  have mx : (a.fields C).peak 0 = 0 := VarianceRAM.Data.peak_zero _
  refine ⟨by rw [o.next,n],by rw [o.ptr,q],by rw [o.scan.prog.peak,mx,Nat.cast_zero],
    by rw [o.cache_scales.2.2.2.2,zero_mul,Nat.cast_zero],by rw [o.stride,Plan.stride,mx],
    fun i hi => fr _ (by rw [high_iff hi,n]; omega)⟩

def full : Plan 0 2 2 := ⟨by decide,258,269,2,0,6,8,by decide,by decide⟩
def signed := GramRebase.cache 11 GramRAM.exampleA GramRAM.exampleTarget

def fraction : ℚ := ⟨3,4,by decide,by decide⟩
theorem full_Q : full.Q = fraction := by
  have h := Rat.num_div_den fraction
  rw [← h]
  change full.Q = (↑(3:ℤ) : ℚ) / (↑(4:ℕ) : ℚ)
  norm_num [Plan.Q,full]

/-- The second target is negative. Raw 6/8 becomes 3/4 and the factors
from the cache are applied before normalization. -/
theorem signed_full (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    ∃ s, Input full signed s ∧ (∀ i ≥ 269, s i = old i) ∧
    let z := {init s with pc := pc, time := clock, peak := peak}
    ∃ y k, Execution full signed (host pc text tail) z y k ∧
      y.pc = pc+231 ∧ y.mem 155 = 269 ∧ y.mem 157 = 277 ∧ y.mem 113 = 281 ∧
      WordsAt y.mem 269 [2,-1,0,9,5,-3] ∧ WordsAt y.mem 275 [1,1] ∧
      WordsAt y.mem 277 [363,8,121,6] ∧ y.mem 204 = 3 ∧ y.mem 205 = 4 ∧
      y.mem 159 = old 159 ∧ y.mem 281 = old 281 := by
  obtain ⟨s,h,fr,dirty,_⟩ := realize full signed (by decide) old
  refine ⟨s,h,dirty,?_⟩
  intro z
  obtain ⟨y,k,e⟩ := placed (z:=z) h rfl (host_at pc text tail)
  have o := e.output
  have a := o.unsheared
  have b := o.diagonal full.shape.M
  have p := o.pairs
  rw [show zm (ShearRAM.cacheLines signed full.hk) ++ vw (ShearRAM.cacheTargets signed full.hk) =
    [2,-1,0,9,5,-3] by decide] at a
  have db : WordsAt y.mem 275 [1,1] := b
  rw [show pairWords full signed = [363,8,121,6] by
    unfold pairWords Plan.fields
    rw [full_Q]
    decide] at p
  exact ⟨y,k,e,e.paid.pc,o.base,o.ptr,o.next,a,db,p,o.cache_scales.1.trans (by rw [full_Q]; decide),
    o.cache_scales.2.1.trans (by rw [full_Q]; decide),(e.finalFrame.registers 159 (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (fr _ (by decide)),
    (e.finalFrame.beyond _ (by decide)).trans (dirty _ (by decide))⟩

def interior : Plan 0 3 1 := ⟨by decide,258,277,1,0,6,6,by decide,by decide⟩
def request := {EndLeaf.Boundary.three with J := 1}

theorem interior_Q : interior.Q = 1 := by norm_num [Plan.Q,interior]

theorem compatible : Compatible interior 3 CacheLeaf.Boundary.X CacheLeaf.Boundary.y request :=
  ⟨CacheLeaf.Boundary.represents,LeafPorts.Boundary.three_full,rfl,rfl,by rw [interior_Q]; decide⟩

/-- The two unrequested lines are skipped and all three columns of the
first line are kept even though the cut is only one. -/
theorem partial_cut (pc : ℕ) (tail : Program) :
    ∃ s, Input interior CacheLeaf.Boundary.C s ∧ Guest.Clean 277 s ∧
    let z := {init s with pc := pc}
    ∃ y k, Execution interior CacheLeaf.Boundary.C (host pc text tail) z y k ∧
      Identity interior CacheLeaf.Boundary.C request y.mem ∧
      WordsAt y.mem 277 [9,9,0,0] ∧ WordsAt y.mem 282 [1,1] ∧
      y.mem 158 = 582680415456 ∧ Guest.Clean 284 y.mem := by
  obtain ⟨s,h,_,_,f⟩ := realize interior CacheLeaf.Boundary.C (by decide) 0
  have cl := f (fun _ _ => rfl)
  refine ⟨s,h,cl,?_⟩
  intro z
  obtain ⟨y,k,e⟩ := placed (z:=z) h rfl (host_at pc text tail)
  have id := e.output.identity compatible
  have raw := e.output.unsheared
  rw [show zm (ShearRAM.cacheLines CacheLeaf.Boundary.C interior.hk) ++
    vw (ShearRAM.cacheTargets CacheLeaf.Boundary.C interior.hk) = [9,9,0,0] by decide] at raw
  have width := e.output.pairs
  rw [show pairWords interior CacheLeaf.Boundary.C = [1,1] by
    unfold pairWords Plan.fields
    rw [interior_Q]
    decide] at width
  exact ⟨y,k,e,id,raw,width,e.output.stride.trans (by
    unfold Plan.stride
    have w : (interior.fields CacheLeaf.Boundary.C).peak 1 = 1 := by
      unfold Plan.fields
      rw [interior_Q]
      decide
    rw [w]
    decide),e.finalFrame.clean cl⟩

#print axioms zero_cut
#print axioms signed_full
#print axioms partial_cut
end Tests

end CVPRelease.ChartPack
