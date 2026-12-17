import ExactCVP.ReleasePairEndBoundary

/-! # Aliasing, a signed winner at equality, and a right-list miss -/
namespace CVPRelease.PairEnd.Boundary
open LinftySVP.Algorithm (Memory State Program run run_add)
open OrientFork (Request)
open OrientFork.Test (xs ys table scores)
open OrientSwitch.Test (sample entry)
open ScoreFold.Test (basis target)
open Spec (Coeff)

noncomputable def tied := sample 3 xs ys
noncomputable def source := (entry 3 xs ys).mem

theorem alias_entry : Entry tied (initial tied source).mem := by
  obtain ⟨raw,high,clean⟩ := OrientSwitch.Test.input (q := 3) (by decide)
    (.inl rfl) (.inl rfl)
  exact prepare ⟨⟨high.left,raw.layout.left.last⟩,⟨high.right,raw.layout.right.last⟩,
    ⟨high.shift,raw.layout.shift.last⟩,⟨high.matrix,raw.layout.matrix.last⟩,
    ⟨high.target,raw.layout.target.last⟩⟩
    ⟨raw.left,raw.right,raw.shift,raw.matrix,raw.target⟩ clean

/-- The two sums are -5 and 1. Both keys equal 9, so the first row
must survive. The right table aliases the second left row, and the shift
aliases the matrix. The link reservation shifts all four working cells. -/
theorem tied_row {u : Memory} (res : OrientFork.Searched (nested tied) u) :
    u 270 = -5 ∧ u 271 = 1 ∧ u 272 = 9 ∧ u 273 = 9 ∧
    u 33 = 0 ∧ u 220 = 9 ∧ u 217 = 274 ∧ u 225 = 275 ∧ u 274 = -5 := by
  have sol : SparsePairs.Result (nested tied).bases basis target xs ys
      (ActualTags.bitLift fun _ => true) u := res.result
  have sums := sol.integer.scan.sums
  have keys := sol.integer.scan.scores
  obtain ⟨i,best,index,key,_,copy⟩ := sol.integer.scan.winner (by decide)
  rw [scores] at keys best key
  rw [table] at sums copy
  have first : i = ⟨0,by decide⟩ := by
    apply Fin.ext
    apply SparsePairs.constant_first (by decide) best
    intro j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  subst i
  let : NeZero (xs.length*ys.length) := ⟨by decide⟩
  exact ⟨sums 0 0,sums 1 0,keys 0,keys 1,index,key,res.ptrs.answer,res.ptrs.tail,copy 0⟩

theorem cutoff (Z : Program) :
    let s := initial tied source
    tied.count = tied.cutoff ∧
    ∃ z, run (host tied.c Z) (18+(tied.sparseTicks+5)) s = PMF.pure z ∧
      z.time ≤ s.time + price tied (host tied.c Z) Z 0 s ∧
      z.pc = 7071+32*Z.length ∧ z.halted = false ∧ z.mem 257 = -(2^251) ∧
      z.mem 268 = -2 ∧ z.mem 270 = -5 ∧ z.mem 271 = 1 ∧ z.mem 272 = 9 ∧ z.mem 273 = 9 ∧
      z.mem 33 = 0 ∧ z.mem 220 = 9 ∧ z.mem 217 = 274 ∧ z.mem 225 = 275 ∧
      z.mem 274 = -5 ∧ Guest.Clean 275 z.mem := by
  intro s
  have eq : tied.count = tied.cutoff := by decide
  obtain ⟨μ,h⟩ := small_only (s := s) id 0 (by decide) eq.le alias_entry rfl (here tied.c Z)
  obtain ⟨z,pure,path,out,_,_,_⟩ := h.sparse eq.le
  have time := (h.stage.post ⟨tied.choice,z,18+(tied.sparseTicks+5)⟩
    (by rw [pure,PMF.mem_support_pure_iff])).2
  obtain ⟨a,b,d,ν,g,pre,route,close,joint⟩ := h.dispatch
  obtain ⟨y,ret,one⟩ := route.sparse eq.le
  obtain ⟨v₀,v₁,k₀,k₁,idx,key,ptr,top,win⟩ := tied_row ret.result
  have c := close ⟨tied.choice,y,tied.sparseTicks⟩ (by rw [one,PMF.mem_support_pure_iff]; rfl)
  have endp : run (host tied.c Z) 5 y = PMF.pure z := by
    rw [run_add,pre.run_eq,PMF.pure_bind,run_add] at path
    have body : run (host tied.c Z) tied.sparseTicks b = PMF.pure y := ret.paid.span.run
    rwa [body,PMF.pure_bind] at path
  have final : (g ⟨tied.choice,y,tied.sparseTicks⟩).state = z := by
    have mem : z ∈ (run (host tied.c Z) 5 y).support := by rw [endp, PMF.mem_support_pure_iff]
    have last : run (host tied.c Z) 5 y =
        PMF.pure (g ⟨tied.choice,y,tied.sparseTicks⟩).state := c.pop.path.run_eq
    rw [last,PMF.mem_support_pure_iff] at mem
    exact mem.symm
  have f := c.pop.path.frame
  rw [final] at f
  have fresh := out.clean
  have tail : z.mem 225 = 275 := (f 225 (by decide)).trans top
  rw [tail] at fresh
  have tgt : z.mem 268 = -2 :=
    (out.raw.target 0).trans ScoreFold.Test.cleared.2
  refine ⟨eq,z,path,time,?_,out.live,out.link.trans (dirty tied source).2.2.2.2.2.2,tgt,
    (f _ (by decide)).trans v₀,(f _ (by decide)).trans v₁,(f _ (by decide)).trans k₀,
    (f _ (by decide)).trans k₁,(f _ (by decide)).trans idx,(f _ (by decide)).trans key,
    (f _ (by decide)).trans ptr,tail,(f _ (by decide)).trans win,fresh⟩
  rw [out.pc]
  change 1 + (7070+32*Z.length) = _
  omega

theorem right_empty (Z : Program) :
    let r := sample 3 xs []
    let s := initial r source
    ∃ z, run (host r.c Z) 99 s = PMF.pure z ∧ z.mem 217 = 270 ∧ z.mem 225 = 271 ∧
      z.mem 270 = 0 ∧ z.mem 257 = -(2^251) ∧ Guest.Clean 271 z.mem := by
  intro r s
  have layout : DenseFeed.Layout (OrientLink.data r) := by
    constructor <;> constructor <;> decide
  obtain ⟨a,_,clean⟩ := OrientSwitch.Test.input (q := 3) (by decide) (.inl rfl) (.inl rfl)
  have e : Entry r s.mem := prepare layout
    ⟨a.left,fun i => Fin.elim0 i,a.shift,a.matrix,a.target⟩ clean
  obtain ⟨z,path,_,post,ptr,top,row,fresh,_⟩ := PairEnd.empty (s := s) (by decide) (.inr rfl)
    e rfl (here r.c Z)
  rw [show 5*(1-CVP.Parameters.hot r.c 1)+8*1+86 = 99 by decide] at path
  exact ⟨z,path,ptr,top,row 0,post.link.trans (dirty r source).2.2.2.2.2.2,fresh⟩

/-- A positive-rank dense example. Both tables refer to the same two
rows. The four products exceed the cutoff of two. The old target and
link are checked on the very exit receiving the selected physical row. -/
noncomputable def doubled : Request 1 1 :=
  { tied with c := CVP.Parameters.paper, ys := xs, y := tied.x }

theorem dense_alias {Z : Program} (tri : Spec.Triangle Z (1/648)) :
    let s := initial doubled source
    let P := host doubled.c Z
    doubled.cutoff < doubled.count ∧
    ∃ T K μ, Detailed P Z T K doubled s μ ∧
      ∀ z ∈ μ.support, z.state.mem 257 = -(2^251) ∧ z.state.mem 268 = -2 ∧
        (∃ v p, Selection doubled P Z K s v z p ∧
          z.state.mem (p.pointer doubled) = z.value 0 ∧
          265 ≤ p.pointer doubled ∧ p.pointer doubled < p.top + 1 ∧
          Guest.Clean (p.top+1) z.state.mem) := by
  intro s P
  have big : doubled.cutoff < doubled.count := by decide
  obtain ⟨raw,high,clean⟩ := OrientSwitch.Test.input (q := 3) (by decide)
    (.inl rfl) (.inl rfl)
  have e : Entry doubled s.mem :=
    prepare ⟨⟨high.left,raw.layout.left.last⟩,⟨high.left,raw.layout.left.last⟩,
      ⟨high.shift,raw.layout.shift.last⟩,⟨high.matrix,raw.layout.matrix.last⟩,
      ⟨high.target,raw.layout.target.last⟩⟩
      ⟨raw.left,raw.left,raw.shift,raw.matrix,raw.target⟩ clean
  obtain ⟨T,K,_,rate,calls⟩ := Signed.calls_of_triangle Z tri
  obtain ⟨μ,h⟩ := detailed (r := doubled) (s := s) CVP.Parameters.paper_fits calls rate
    e rfl (here doubled.c Z)
  obtain ⟨_,ν,f,_,_,_,_,joint,deliver⟩ := h.dense big
  refine ⟨big,T,K,μ,h,?_⟩
  intro z hz
  rw [joint] at hz
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain ⟨p,chosen⟩ := deliver v hv
  have post := chosen.post
  have room := post.room
  have lo := post.base
  have fresh := post.clean
  have cell := post.row 0
  rw [chosen.ptr,Int.toNat_natCast] at lo cell room
  rw [chosen.cursor,Int.toNat_natCast] at room fresh
  exact ⟨post.link.trans (dirty doubled source).2.2.2.2.2.2,
    (post.raw.target 0).trans ScoreFold.Test.cleared.2,v,p,chosen,cell,lo,room,fresh⟩

#print axioms dense_alias
#print axioms alias_entry
#print axioms tied_row
#print axioms cutoff
#print axioms right_empty
end CVPRelease.PairEnd.Boundary
