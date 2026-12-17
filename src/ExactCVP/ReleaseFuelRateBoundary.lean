import ExactCVP.ReleaseFuelRateRetain

/-! # Boundary executions of the full caller and tests of the numerical envelopes -/
namespace CVPRelease.FuelRate.Boundary

open LinftySVP.Algorithm (Memory Program State run)
open CVP.Parameters (Schedule cold hot labels)
open Spec (Basis Coeff)
open GridSolve (positions)

theorem code_lengths (pc : ℕ) :
    (CorrFuel.code pc).length = 102 ∧
    (ScheduleRAM.code (LinftySVP.Layered.block ListFuel.ops) (pc+102)).length = 5 ∧
    (ListReturn.program (pc+107)).length = 683 ∧ (ListFuel.program pc).length = 790 :=
  ⟨CorrFuel.code_length _,rfl,ListReturn.length _,ListFuel.length _⟩

/-- The zero label count still calls both targets 128 times. The pure
zero fallback adds no request. This is a schedule test at the boundary,
independent of the large-rank regime. -/
theorem zero_rank {m : ℕ} (A : Basis m 0) (sch : Schedule) (tags : Tags 0) :
    repetitions sch 0 = 128 ∧ directCount A sch = 1 ∧ hotCount A sch = 256 ∧
    (slots A sch tags).length = 257 := by
  have upper : hot sch 0 = 0 := Nat.zero_div _
  have lab : labels sch 0 = 0 := by rw [labels,upper]
  have lower : cold sch 0 = 0 := by rw [cold,lab]
  have full : (positions A 0).length = 1 := by
    have all : GridSolve.allowed A 0 = fun _ => true := by
      funext q
      simp [GridSolve.allowed]
    simp [positions,all,GridSolve.widths,Grid.squares,Grid.matrixGrid_length]
  rw [shape,hotCount,directCount,lower,upper,full,repetitions,GridArgs.pair_count,lab]
  decide

theorem first_label :
    repetitions ⟨1,1⟩ 100000 = 256 ∧ 2 * repetitions ⟨1,1⟩ 100000 = 512 ∧
    labels ⟨1,1⟩ 100000 * 6 = 6 ∧ labels ⟨1,1⟩ 99999 * 6 = 0 := by decide

theorem zero_prefix (sch : Schedule) (n L P f g : ℕ) (C : ℕ → Call) (F : ℕ → ℕ)
    (start : (F 0).size ≤ f) :
    Run sch n L P f g C F 0 ∧
    ∑ i ∈ Finset.range 0, (C i).price = 0 := by
  refine ⟨⟨⟨fun _ bad => (Nat.not_lt_zero _ bad).elim,Nat.zero_le _⟩,
    fun _ bad => (Nat.not_lt_zero _ bad).elim,start,fun _ bad => (Nat.not_lt_zero _ bad).elim,
    fun _ bad => (Nat.not_lt_zero _ bad).elim⟩,by simp⟩

def line : Basis 1 1 := Matrix.of fun _ _ => ⟨1,1,by decide,by decide⟩
def roots : List (Coeff 1) := [![0],![1]]

def test (a pc : ℕ) := packed 258 line (fun _ => RationalChart.Exact.zero) [] roots a 0 36 100 6 6 pc

theorem reduced (a pc : ℕ) :
    (test a pc).scale = 9/25 ∧ (test a pc).margin = 1 ∧ (test a pc).cap = 10 ∧
    (test a pc).kept.length = 2 ∧ (test a pc).dest = 302 ∧ (test a pc).endAt = 304 := by
  let c := test a pc
  have scale : c.scale = 9/25 := by change ((36:ℕ) : ℚ) / ((100:ℕ) : ℚ) = _; norm_num
  have margin : c.margin = 1 := by change ((6:ℤ) : ℚ) / ((6:ℤ) : ℚ) = _; norm_num
  have cap : c.cap = 10 := by
    rw [Call.cap,scale]
    change CleanList.cap line 0 (9/25) = 10
    decide +kernel
  have kept : c.kept = roots := by
    change CleanList.survivors line 0 [] roots c.cap = _
    rw [cap]
    rfl
  have size : c.kept.length = 2 := by rw [kept]; rfl
  have endAt : c.endAt = 304 := by
    rw [c.cursor.1,size]
    rfl
  have eq := c.capacity.2.2
  rw [endAt,size] at eq
  change 304 = c.dest + 2*1 at eq
  exact ⟨scale,margin,cap,size,show c.dest = 302 by omega,endAt⟩

theorem two (a pc : ℕ) :
    (CleanSetup.rawRows (test a pc).tail.desc line 0 (test a pc).kept).length = 2 := by
  let c := test a pc
  have cap : c.cap = 10 := (reduced a pc).2.2.1
  have kept : c.kept = roots := by
    change CleanList.survivors line 0 [] roots c.cap = _
    rw [cap]
    rfl
  change (CleanList.trim line 0 c.margin (CleanList.representatives line 0 c.kept)).length = _
  rw [show c.margin = 1 from (reduced a pc).2.1,kept]
  decide +kernel

/-- Two survivors at the cutoff versus the same two survivors over it.
Both words of the returned table remain old throughout the rejected call.
The incoming cap register is deliberately negative. -/
theorem cutoff (pre post : Program) (old : Memory) (a : ℕ) :
    let c := test a pre.length
    let H := pre ++ ListFuel.program pre.length ++ post
    ∃ s z k, s.pc = pre.length ∧ s.mem 126 = -99 ∧ run H k s = PMF.pure z ∧
      z.pc = pre.length+790 ∧ z.mem 218 = 302 ∧ z.mem 248 = 304 ∧
      (∃ v u i j, Path c H s v u z i j ∧ v.mem 126 = 10 ∧ u.mem 126 = 10 ∧
        v.mem 132 = 36 ∧ v.mem 133 = 100 ∧ u.mem 133 = 6 ∧ u.mem 134 = 6) ∧
      (a = 0 → z.mem 41 = 0 ∧ 0 < z.mem 46 ∧ TrimRAM.readRows 1 z.mem = [] ∧
        ∀ j ≤ k, ∀ y ∈ (run H j s).support, y.mem 302 = old 302 ∧ y.mem 303 = old 303) ∧
      (a = 1 → z.mem 41 = 2 ∧ z.mem 46 = 0) ∧
      k ≤ cost c ∧ z.time ≤ 92 + cost c := by
  intro c H
  obtain ⟨s,z,k,pc,clock,_,_,dirty,fr,ret,_,_⟩ :=
    relocated (by decide : 258 ≤ 258) line 0 [] roots a 0 (by decide : 0 < 36)
      (by decide : 0 < 100) 6 (by decide : (0:ℤ) < 6) pre post 92 0 (old.update 126 (-99))
  have path : Placed c H s z k := ret.path
  obtain ⟨_,_,cap,_,dest,stop⟩ := reduced a pre.length
  have raw : (CleanSetup.rawRows c.tail.desc c.A c.t c.kept).length = 2 := two a pre.length
  have check := path.gate
  change (z.mem 22 = _) ∧ _ ∧ _ ∧ _ ∧ _ at check
  have site : z.mem 218 = (c.dest : ℤ) := path.out.address
  have next : z.mem 248 = (c.endAt : ℤ) := path.out.next
  refine ⟨s,z,k,pc,dirty.trans (by simp),path.law,path.pc.trans (by rw [pc]),
    site.trans (congrArg Nat.cast dest),next.trans (congrArg Nat.cast stop),?_,?_,?_,
    ret.fuel,ret.time.trans (by rw [clock]; exact le_rfl)⟩
  · obtain ⟨v,u,i,j,r,_⟩ := path.stages
    exact ⟨v,u,i,j,r,r.first.ports.1.trans (congrArg Nat.cast cap),
      r.first.ports.2.1.trans (congrArg Nat.cast cap),r.first.compute.input.num,
      r.first.compute.input.den,r.first.next.num,r.first.next.den⟩
  · intro eq
    have short : 2^(c.a+18*c.d) < (CleanSetup.rawRows c.tail.desc c.A c.t c.kept).length := by
      rw [raw]; change 2^(a+18*0) < 2; rw [eq]; decide
    obtain ⟨cnt,rows⟩ := check.2.2.2.1 short
    have zero : c.result.length = 0 := by rw [← path.out.rows,rows]; rfl
    have used : c.used = 302 := by rw [Call.used,zero,zero_mul,Nat.add_zero]; exact dest
    refine ⟨cnt,check.2.2.1.mpr short,rows,fun j hj y hy => ?_⟩
    have same (i : ℕ) (hi : 302 ≤ i) : y.mem i = old i :=
      (path.unused (used.le.trans hi) hj hy).trans ((fr i
        ((show c.plan.free ≤ 302 by change 266 ≤ 302; decide).trans hi)).trans
          (by simp [Finsupp.update_apply,show i ≠ 126 by omega]))
    exact ⟨same _ le_rfl,same _ (by decide)⟩
  · intro eq
    have exactCap : (CleanSetup.rawRows c.tail.desc c.A c.t c.kept).length = 2^(c.a+18*c.d) := by
      rw [raw]; change 2 = 2^(a+18*0); rw [eq]; rfl
    obtain ⟨diff,rows⟩ := check.2.2.2.2 exactCap
    exact ⟨path.out.count.trans (by rw [← path.out.rows,rows,raw]; rfl),diff⟩

/-- No roots or moves, stale peak, and a nonzero word exactly at the
returned cursor. The write bound is 810, independent of the dictionary
cardinality. The final table has no occupied rows. -/
theorem sparse128 (pre post : Program) (old : Memory) :
    let A : Basis 0 128 := 0
    let c := packed 258 A 0 [] [] 0 0 64 64 0 1 pre.length
    let F : ℕ := 655 + 3*2^128
    let H := pre ++ ListFuel.program pre.length ++ post
    ∃ s z k, Placed c H s z k ∧ s.pc = pre.length ∧ z.pc = pre.length+790 ∧
      z.mem 41 = 0 ∧ z.mem 218 = (F:ℤ) ∧ z.mem 248 = (F:ℤ) ∧
      (z.mem 248).toNat.size = 130 ∧ (footprint c).card ≤ 810 ∧
      ∀ j ≤ k, ∀ v ∈ (run H j s).support, v.mem F = -17 := by
  intro A c F H
  obtain ⟨s,z,k,pc,_,_,_,_,oldTail,r,_,_⟩ :=
    relocated (by decide : 258 ≤ 258) A 0 [] [] 0 0 (by decide : 0 < 64)
      (by decide : 0 < 64) 0 (by decide : (0:ℤ) < 1) pre post 81 0 (old.update F (-17))
  have h : Placed c H s z k := r.path
  have empty : c.kept.length = 0 := rfl
  have endAt : c.endAt = F := by
    rw [c.cursor.1,empty]
    change 260 + FinishRate.cells 0 128 0 0 0 = 655 + 3*2^128
    decide
  have dest := c.capacity.2.2
  rw [empty,zero_mul,Nat.add_zero] at dest
  have addr : z.mem 218 = (F:ℤ) := h.out.address.trans (congrArg Nat.cast (dest.symm.trans endAt))
  have next : z.mem 248 = (F:ℤ) := h.out.next.trans (congrArg Nat.cast endAt)
  have count := Nat.eq_zero_of_le_zero (c.lengths.1.trans_eq empty)
  refine ⟨s,z,k,h,pc,h.pc.trans (by rw [pc]),h.out.count.trans (congrArg Nat.cast count),
    addr,next,?_,(sparse h.ready.positive).trans ?_,?_⟩
  · rw [next,Int.toNat_natCast]
    decide
  · change writeLimit 0 128 0 0 ≤ 810
    decide
  · intro j hj v hv
    have ge : c.plan.free ≤ F := c.used_range.1.trans (c.used_range.2.trans_eq endAt)
    exact (h.unused (c.used_range.2.trans_eq endAt) hj hv).trans
      ((oldTail F ge).trans (by simp))

/-- Duplicate roots, three zero-column moves, and unreduced zero margin.
The list count is one although its dense table occupies zero cells. -/
theorem zero_stride (pre post : Program) (old : Memory) :
    let A : Basis 0 0 := 0
    let c := packed 258 A 0 [0,0,0] [0,0] 0 0 6 8 0 8 pre.length
    let H := pre ++ ListFuel.program pre.length ++ post
    ∃ s z k, Placed c H s z k ∧ s.mem 125 = 3 ∧ s.mem 128 = 2 ∧ s.mem 129 = 260 ∧
      z.mem 41 = 1 ∧ z.mem 218 = 287 ∧ z.mem 248 = 287 ∧ TrimRAM.readRows 0 z.mem = [0] := by
  intro A c H
  obtain ⟨s,z,k,_,_,_,start,_,_,r,_,_⟩ :=
    relocated (by decide : 258 ≤ 258) A 0 [0,0,0] [0,0] 0 0 (by decide : 0 < 6)
      (by decide : 0 < 8) 0 (by decide : (0:ℤ) < 8) pre post 0 0 old
  have h : Placed c H s z k := r.path
  have kept : c.kept.length = 2 := by
    change (CleanList.survivors (0 : Basis 0 0) 0 [0,0,0] [0,0] c.cap).length = 2
    have positive : 0 < c.cap := by unfold Call.cap CleanList.cap; omega
    cases eq : c.cap with
    | zero => omega
    | succ n => rfl
  have endAt : c.endAt = 287 := by rw [c.cursor.1,kept]; rfl
  have eq := c.capacity.2.2
  change c.endAt = c.dest + c.kept.length*0 at eq
  rw [endAt,mul_zero,Nat.add_zero] at eq
  have one : c.result = [0] := by
    have same : c.kept = [0,0] := by
      apply List.ext_getElem
      · exact kept
      · intro j _ _
        exact funext fun i => Fin.elim0 i
    rw [Call.result,CleanList.programByIds_eq]
    change CleanList.checked 0 0 (CleanList.trim (0 : Basis 0 0) 0 c.margin
      (CleanList.representatives 0 0 c.kept)) = _
    have zero : c.margin = 0 := by change ((0:ℤ) : ℚ) / ((8:ℤ) : ℚ) = 0; norm_num
    rw [same,zero]
    apply List.ext_getElem
    · exact (show (CleanList.checked 0 0 (CleanList.trim (0 : Basis 0 0) 0 0
        (CleanList.representatives (0 : Basis 0 0) 0 [0,0]))).length = 1 by decide +kernel)
    · intro i _ _; exact funext fun j => Fin.elim0 j
  obtain ⟨_,_,_,num,_,cnt,free⟩ := start.pointers
  exact ⟨s,z,k,h,num,cnt,free,h.out.count.trans (by rw [one]; rfl),
    h.out.address.trans (congrArg Nat.cast eq.symm),h.out.next.trans (congrArg Nat.cast endAt),
    h.out.rows.trans one⟩

/-- The two actual query types share a scale, tag, and unreduced margin.
One input forest has a single signed root and the other is empty. This
tests the deterministic caller without imposing a sampling event. -/
theorem unequal {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    {u g : Grid.Width} (first : u ∈ scales A (cold sch n)) (second : g ∈ scales A (hot sch n))
    (w : Fin n → Bool) (r : Coeff n) (pre post : Program) (old : Memory) :
    let left := warm (packedSite 258 m n 0 1 pre.length) A t sch [] [r] u g w false
    let right := warm (packedSite 258 m n 0 0 pre.length) A t sch [] [] u g w true
    let H := pre ++ ListFuel.program pre.length ++ post
    ∃ a b x y i j, Placed left H a x i ∧ Placed right H b y j ∧
      a.mem 138 = b.mem 138 ∧ a.mem 139 = b.mem 139 ∧
      x.mem 41 = 1 ∧ y.mem 41 = 0 ∧
      TrimRAM.readRows n x.mem = [r] ∧ TrimRAM.readRows n y.mem = [] := by
  intro left right H
  obtain ⟨hx,hy⟩ := InputBounds.square_positive (List.mem_filter.mp second).1
  have den : (0:ℤ) < u.2 := by
    exact_mod_cast (InputBounds.square_positive (List.mem_filter.mp first).1).2
  let num := ((labels sch n * u.1 : ℕ) : ℤ)
  have lp : left = packed 258 A (query A t w false) [] [r] (CVP.Parameters.table n)
      (hot sch n) g.1 g.2 num u.2 pre.length := by
    simp only [left,warm,request,ForestInput.prefixOf,List.take_nil]
    rfl
  have rp : right = packed 258 A (query A t w true) [] [] (CVP.Parameters.table n)
      (hot sch n) g.1 g.2 num u.2 pre.length := by
    simp only [right,warm,request,ForestInput.prefixOf,List.take_nil]
    rfl
  obtain ⟨a,x,i,_,_,_,one,_,_,l,_,_⟩ := relocated (by decide : 258 ≤ 258)
    A (query A t w false) [] [r] (CVP.Parameters.table n) (hot sch n) hx hy num den pre post 0 0 old
  obtain ⟨b,y,j,_,_,_,two,_,_,z,_,_⟩ := relocated (by decide : 258 ≤ 258)
    A (query A t w true) [] [] (CVP.Parameters.table n) (hot sch n) hx hy num den pre post 0 0 old
  rw [lp,rp]
  have singleton (c : Call) (v : Coeff c.n) (us : c.us = []) (xs : c.raw = [v])
      (zero : 0 ≤ c.margin) : c.result = [v] := by
    have kept : c.kept = [v] := by
      change CleanList.survivors c.A c.t c.us c.raw c.cap = _
      rw [us,xs]
      have pos : 0 < c.cap := by unfold Call.cap CleanList.cap; omega
      cases he : c.cap with
      | zero => omega
      | succ _ => rfl
    rw [Call.result,CleanList.programByIds_eq]
    change CleanJoint.answer (CleanSetup.params c.tail.desc 1 c.n) c.A c.t c.kept = _
    rw [kept]
    exact CleanJoint.singleton_answer _ rfl zero
  have ge : 0 ≤ (num:ℚ) / ((u.2:ℤ):ℚ) := by unfold num; positivity
  have eq := singleton (packed 258 A (query A t w false) [] [r] (CVP.Parameters.table n)
    (hot sch n) g.1 g.2 num u.2 pre.length) r rfl rfl ge
  have none : (packed 258 A (query A t w true) [] [] (CVP.Parameters.table n)
      (hot sch n) g.1 g.2 num u.2 pre.length).result.length = 0 :=
    Nat.eq_zero_of_le_zero ((Call.lengths _).1.trans (Call.lengths _).2)
  exact ⟨a,b,x,y,i,j,l.path,z.path,one.extras.numerator.trans two.extras.numerator.symm,
    one.extras.denominator.trans two.extras.denominator.symm,
    l.path.out.count.trans (by rw [eq]; rfl),z.path.out.count.trans (congrArg Nat.cast none),
    l.path.out.rows.trans eq,z.path.out.rows.trans (List.eq_nil_of_length_eq_zero none)⟩

#print axioms code_lengths
#print axioms zero_rank
#print axioms first_label
#print axioms zero_prefix
#print axioms line
#print axioms test
#print axioms reduced
#print axioms two
#print axioms cutoff
#print axioms sparse128
#print axioms zero_stride
#print axioms unequal

end CVPRelease.FuelRate.Boundary
