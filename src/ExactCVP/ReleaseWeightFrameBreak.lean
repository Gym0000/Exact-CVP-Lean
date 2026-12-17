import ExactCVP.ReleaseWeightFramePlaced

/-! # Paid subcalls on the very same host trajectory -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open LinftySVP.Algorithm (run_add)
open WindowTable (combinedWindow)
open Edge (ExactRun)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}
variable {P : Program} {s z b : State} {j i : ℕ}

private theorem enter (save : ExactRun W (block saveOps) s.mem u 4 saveWrites)
    (cnt : u 233 = ↑N) (ne : 0 < N) (live : s.halted = false)
    (here : At P s.pc (program s.pc)) :
    ∃ b, run P 5 s = PMF.pure b ∧ b.pc = s.pc+10 ∧ b.halted = false ∧ b.mem = u := by
  change At P s.pc (fragment ctl (lowered (.seq (block saveOps) branch)) s.pc) at here
  obtain ⟨x,hx,ret⟩ := PickRow.returning live save.steps save.frame save.writes
  have start := (ret.placed P here.first _ le_rfl).run
  have pc : x.pc = s.pc+4 := ret.pc
  have arm : At P (s.pc+4) (fragment ctl (lowered (.ifPos r[233] positive (block emptyOps)))
      (s.pc+4)) := here.second
  have get : P[x.pc]? = some (.jmpPos 233 (s.pc+10)) := by
    rw [pc]
    exact (Returning.if_parts arm).1
  have on : 0 < x.mem 233 := by rw [hx,cnt]; exact Int.natCast_pos.mpr ne
  refine ⟨testState 233 (s.pc+10) x,?_,?_,rfl,hx⟩
  · rw [show 5 = 4+1 from rfl,run_add,start,PMF.pure_bind]
    exact test_run ret.live get
  · rw [LinftySVP.Algorithm.Structured.testState_pc, ite_eq_left on]

/-- Both entry and return PCs are actual breakpoints, with charges for
the joined text and for the suffix computed at their respective PCs. -/
structure Visit (P : Program) (s b y' z : State) (j i f : ℕ)
    (X : Data m l) (y : Column m) (D : ℤ) (k : ℕ) (xs : List (Coeff (l-k)))
    (ne : 0 < xs.length) (n : ℕ) : Prop where
  high : 257 < f
  length : j = 5+i+4
  entry : run P 5 s = PMF.pure b
  entryPC : b.pc = s.pc+10
  middle : let W := combinedWindow f X y D k xs n s.mem
           let cap := joinedTicks m l k xs.length n (rawBits s.mem)
           PickRow.Charged W P joined b y' i cap (W.unit (b.pc+452)*cap)
             (scratch f (frontier f m l k xs.length))
  atEnd : run P (5+i) s = PMF.pure y'
  endPC : y'.pc = s.pc+462
  saved : Saved l n k y'.mem
  built : Built f X y D k xs ne (variance s.mem) n y'.mem
  exports : let W := combinedWindow f X y D k xs n s.mem
            PickRow.Charged W P (block publishOps) y' z 4 4 (W.unit (y'.pc+4)*4) portWrites
  ports : Ports f m l k xs.length n z.mem
  exit : run P (5+i+4) s = PMF.pure z

theorem Execution.breakpoint (x : Execution P s z j f X y D k xs n) (ne : 0 < xs.length) :
    ∃ b mid i, Visit P s b mid z j i f X y D k xs ne n := by
  obtain ⟨u,v,i,len,hi,save,cnt,path,keep,h,post⟩ := x.split.stages ne
  obtain ⟨b,pre,pc,on,mem⟩ := enter save cnt ne x.paid.start x.paid.atPC
  obtain ⟨inside₁,inside₂⟩ := inside x.paid.atPC
  rw [← pc] at inside₁
  subst u
  obtain ⟨mid,hmid,ret⟩ := PickRow.returning on path.steps path.frame path.writes
  subst v
  have middle := ret.charge WindowTable.joined_clean hi le_rfl inside₁
  have atEnd : run P (5+i) s = PMF.pure mid := by
    rw [run_add,pre,PMF.pure_bind,middle.returned]
  have pc' : mid.pc = s.pc+462 := by
    rw [ret.pc,pc,WindowTable.joined_size]
  rw [← pc'] at inside₂
  obtain ⟨z',_,tail⟩ := PickRow.returning ret.live post.steps post.frame post.writes
  have last := tail.charge (by rfl) le_rfl le_rfl inside₂
  have exit : run P (5+i+4) s = PMF.pure z := len ▸ x.paid.returned
  have eq : z' = z := by
    rw [run_add,atEnd,PMF.pure_bind] at exit
    exact ExpLoop.same_state (last.returned.symm.trans exit)
  subst z'
  exact ⟨b,mid,i,x.high,len,pre,pc,middle,atEnd,pc',keep,h,last,x.result.ports,exit⟩

/-- The four exports use the builder pointers from the preceding breakpoint.
Their own instruction costs are included in the host trace. -/
theorem Visit.publication {mid : State} {ne : 0 < xs.length}
    (h : Visit P s b mid z j i f X y D k xs ne n) :
    let W := combinedWindow f X y D k xs n s.mem
    run P 4 mid = PMF.pure z ∧ z.pc = mid.pc + 4 ∧
    z.time ≤ mid.time + W.unit (mid.pc+4)*4 ∧
    SameOutside portWrites mid.mem z.mem ∧
    (∀ d, 152 < d → z.mem d = mid.mem d) ∧
    z.mem 150 = mid.mem 221 ∧ z.mem 151 = mid.mem 223 ∧ z.mem 152 = mid.mem 224 ∧
    z.mem 113 = mid.mem 223 + mid.mem 221 := by
  intro W
  have src := h.built.pointers
  obtain ⟨_,cnt,_,cs,rs,_⟩ := src
  have p := h.ports
  refine ⟨h.exports.returned,h.exports.pc,h.exports.cost,h.exports.frame,?_,p.count.trans cnt.symm,
    ?_,?_,?_⟩
  · intro d hd
    exact h.exports.frame _ (by
      simp only [portWrites, Finset.mem_insert, Finset.mem_singleton]
      omega)
  · rw [p.cumulative,cs,sumBase,ite_eq_right ne.ne']; rfl
  · rw [p.table,rs,records,ite_eq_right ne.ne']
  · rw [p.free,frontier_pos ne,limit,cs,cnt,Nat.cast_add]; rfl

#print axioms Execution.breakpoint
#print axioms Visit.publication

end CVPRelease.WeightFrame
