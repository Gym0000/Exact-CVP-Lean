import ExactCVP.ReleaseAppendRootsTraverse

/-! # Cursors, publication order, the empty copy, and the caller's branch -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}

/-- The first eight instructions publish the true cursors and countdown.
The old controller lasts until the entire append is in memory. Only two
instructions remain at the second breakpoint. -/
theorem Physical.cursors (r : Physical P a B base left xs s z)
    (o : PeelRAM.Output a B s.mem) (c : Controller base (left+1) xs s.mem)
    (h : RoomFor a B base xs) (live : s.halted = false) (installed : At P s.pc (code s.pc)) :
    let t := words a B
    let f := 8+(t*8+3)
    ∃ x y : CPU, execute P 8 s = PMF.pure x ∧ x.pc = s.pc+8 ∧
      Live t (dest a B) (cursor base xs) x.mem ∧
      x.mem 23 = s.mem 118 + s.mem 117 * a.n ∧ x.mem 21 = s.mem 212 * a.n ∧
      execute P f s = PMF.pure y ∧ y.pc = s.pc+18 ∧ execute P 2 y = PMF.pure z ∧
      y.mem 23 = (cursor base (xs++answer a B) : ℤ) ∧
      WordsAt y.mem base (cw (xs++answer a B)) ∧
      WritePrefix P s f (loopWrites (cursor base xs) t) ∧
      ∀ j ≤ f, ∀ u ∈ (execute P j s).support, Controller base (left+1) xs u.mem := by
  intro t f
  obtain ⟨u,v,start,ptr,loop,done,_⟩ :=
    stream_exact (arguments o c) (room c h) (source_fits o _ _)
  obtain ⟨x,hx,xpc,xon,first⟩ := start.steps s rfl
  subst u
  have go := (first P live installed.first _ le_rfl).run
  have atLoop : At P x.pc (LayerInit.code copyLoop x.pc) := xpc.symm ▸ installed.second.first
  obtain ⟨y,hy,ypc,_,second⟩ := loop.steps x rfl
  subst v
  have rest := (second P (xon live) atLoop _ le_rfl).run
  have pre : WritePrefix P s f (loopWrites (cursor base xs) t) := writePrefix_append go
    (start.writes P s rfl live installed.first) (loop.writes P x rfl (xon live) atLoop)
  have hi : 256 < cursor base xs := c.high.trans_le (Nat.le_add_right ..)
  have keep (j : ℕ) (hj : j ≤ f) (u : CPU) (hu : u ∈ (execute P j s).support) :
      Controller base (left+1) xs u.mem := by
    have fr := pre.frame j hj u hu
    have lo := c.high
    apply c.keep
    · intro q l g
      exact fr _ (by rw [mem_loop]; omega)
    · intro q l g
      exact fr _ (by rw [mem_loop]; omega)
  have goY : execute P f s = PMF.pure y := LayerJoin.follow go rest
  refine ⟨x,y,go,xpc,ptr,?_,?_,goY,?_,?_,?_,?_,pre,keep⟩
  · rw [ptr.dst,c.ptr,c.stored]; simp
  · rw [ptr.count,o.count]; simp
  · rw [ypc,xpc,Nat.add_assoc]; rfl
  · apply LayerJoin.remaining goY
    rw [show f+2 = ticks t by unfold f ticks; omega]
    exact r.returned.span.run
  · rw [cursor_append]
    exact done.live.dst
  · apply join_rows (keep f le_rfl y (by rw [goY]; simp)).words
    intro i
    have lt := i.isLt.trans_le (cw_size _).le
    exact (done.copied _ lt).trans (o.words i)

/-- An empty source, zero quota, and a nonempty zero-stride table all
take the same 13 ticks. No high cell is accessed by the copy. -/
theorem Physical.no_words (r : Physical P a B base left xs s z)
    (empty : (answer a B).length = 0 ∨ a.n = 0) :
    execute P 13 s = PMF.pure z ∧
      (∀ j ≤ 13, ∀ u ∈ (execute P j s).support, ∀ q > 256, u.mem q = s.mem q) ∧
      Chunks.Follows P s (List.replicate 13 none) ∧
      z.mem 117 = ((xs.length+(answer a B).length : ℕ) : ℤ) ∧ z.mem 119 = (left : ℤ) := by
  have zero : words a B = 0 := Nat.mul_eq_zero.mpr empty
  have go := r.returned.span.run
  have obs := r.observed
  have pre := r.returned.writes
  rw [zero] at go obs
  rw [footprint,zero] at pre
  refine ⟨go,?_,obs,r.returned.value.copied.stored,r.returned.value.copied.pending⟩
  intro j hj u hu q hi
  exact pre.frame j hj u hu q (by rw [mem_writes]; omega)

/-- A caller may place an ordinary positive jump immediately after
the fragment, with no intervening arithmetic or register moves. -/
theorem Physical.branch (r : Physical P a B base left xs s z) {target : ℕ}
    (fetch : P[s.pc+20]? = some (.jmpPos 119 target)) :
    ∃ y : CPU, execute P (ticks (words a B)+1) s = PMF.pure y ∧
      y.pc = (if 0 < left then target else s.pc+21) ∧ y.mem = z.mem ∧
      y.halted = false ∧ RouteKeysRAM.Paid P s y (ticks (words a B)+1) := by
  have pc : z.pc = s.pc+20 := r.returned.pc
  have atZ : P[z.pc]? = some (.jmpPos 119 target) := pc.symm ▸ fetch
  have go := LayerJoin.follow r.returned.span.run (test_run r.returned.live atZ)
  refine ⟨_,go,?_,rfl,rfl,RouteKeysRAM.paid_of_run go rfl⟩
  rw [LinftySVP.Algorithm.Structured.testState_pc,r.returned.value.copied.pending,pc]
  simp [Nat.add_assoc]

#print axioms Physical.cursors
#print axioms Physical.no_words
#print axioms Physical.branch

end CVPRelease.AppendRoots
