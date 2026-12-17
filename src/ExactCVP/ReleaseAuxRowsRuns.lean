import ExactCVP.ReleaseAuxRowsScan

/-! # Both library calls in the same deterministic execution -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm (init)
open PickRow (Return returning)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}
variable {k : ℕ}

abbrev machineWindow (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c) (F : ℕ) :=
  window (15*d+r) c q.J F (CacheLeaf.shearBits C q)

abbrev budget (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c) :=
  ticks (15*d+r) c q.J (CacheLeaf.shearBits C q)

/-- Keep both call sites, the actual materializer access log, the
intervening register moves and the exit of the batch loop. The witness
is independent of the instructions surrounding the placed fragment. -/
def Calls (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (s z : State) (k : ℕ) : Prop :=
  let n := 15*d+r
  let W := machineWindow C q F
  let a := request d r q.J F
  let L := ShearMatrixRAM.ticks a
  ∃ x y b e i l t f,
    k = i + (L + (l + (t+f))) ∧
    Return W (block setupOps) s x i (rg 210 7) ∧
    ShearMatrixRAM.Input a x.mem ∧
    Return W ShearMatrixRAM.text x y L (ShearMatrixRAM.writes a) ∧
    ShearMatrixRAM.Trace W ShearMatrixRAM.text x.mem y.mem L (ShearMatrixRAM.writes a)
      (ShearMatrixRAM.schedule a) (ShearMatrixRAM.rounds a) ∧
    ShearMatrixRAM.Result a x.mem y.mem ∧
    Return W (block linkOps) y b l (rg 210 6) ∧
    CacheLeaf.RowsInput C q (ptr n c src F) b.mem ∧
    Return W batchText b e t (batchWrites (dst n F) n c) ∧
    Scanned C q src F e.mem ∧
    Return W (block publishOps) e z f publishWrites ∧
    i ≤ 9 ∧ l ≤ 6 ∧ t ≤ batchTicks n (CacheLeaf.shearBits C q) c ∧ f ≤ 2

structure Path (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (s z : State) (k : ℕ) : Prop where
  calls : Calls C q src F s z k
  whole : Return (machineWindow C q F) text s z k (writes d r c q.J F)
  count : k ≤ budget C q
  output : Output q F z.mem

theorem path (hd : d = 0) (level : q.J = j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk j src F s.mem) (live : s.halted = false) :
    ∃ z k, Path (cache D X y) q src F s z k := by
  let w := CacheLeaf.shearBits (cache D X y) q
  let a := request d r q.J F
  obtain ⟨m₁,i,st₁,hi,entry,fr₁,pr₁⟩ := setup (w := w) hd level h
  obtain ⟨x,ex,first⟩ := returning live st₁ fr₁ pr₁
  subst m₁
  have layout := matrix_layout (c := c) (J := q.J) (r := r) (w := w) hd h.front
  obtain ⟨m₂,tr,res⟩ := ShearMatrixRAM.exact_run layout entry
  obtain ⟨y,ey,second⟩ := returning first.live tr.steps tr.frame tr.writes
  subst m₂
  have old := (h.setup fr₁).matrix hd tr.frame
  obtain ⟨m₃,l,st₃,hl,batch,fr₃,pr₃⟩ :=
    link (M := q.M) (w := w) hd old res.ready.toInput res.output
  obtain ⟨b,eb,third⟩ := returning second.live st₃ fr₃ pr₃
  subst m₃
  obtain ⟨m₄,t,st₄,ht,rows,fr₄,pr₄⟩ := scan rep full old.toPacked batch
  obtain ⟨e,ee,fourth⟩ := returning third.live st₄ fr₄ pr₄
  subst m₄
  obtain ⟨m₅,f,st₅,hf,out,fr₅,pr₅⟩ := finish (w := w) h.front rows
  obtain ⟨z,ez,last⟩ := returning fourth.live st₅ fr₅ pr₅
  subst m₅
  exact ⟨z, i + (ShearMatrixRAM.ticks a + (l + (t+f))),
    ⟨x,y,b,e,i,l,t,f,rfl,first,entry,second,tr,res,third,batch,fourth,rows,last,hi,hl,ht,hf⟩,
    first.seq (second.seq (third.seq (fourth.seq last))),
    Nat.add_le_add hi (Nat.add_le_add (ShearMatrixRAM.ticks_le a)
      (Nat.add_le_add hl (Nat.add_le_add ht hf))),out⟩

/-- No initial blankness is needed for this stronger memory contract.
An initially clean tail is inherited beyond the new frontier. -/
structure Result (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (u v : Memory) : Prop extends Output q F v where
  frame : Frame (15*d+r) c F u v
  packed : Packed C q.hk src F v
  clean : Guest.Clean F u → Guest.Clean (next (15*d+r) c F) v

theorem Path.result (p : Path C q src F s z k) (hd : d = 0)
    (h : Packed C q.hk src F s.mem) : Result C q src F s.mem z.mem := by
  have fr := frame hd h.front p.whole.frame
  exact ⟨p.output, fr, h.keep fr.old, fr.clean⟩

theorem runs (hd : d = 0) (level : q.J = j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk j src F u) :
    let C := cache D X y
    Runs (machineWindow C q F) text u (budget C q) (writes d r c q.J F)
      (Result C q src F u) := by
  obtain ⟨z,k,p⟩ := path (s := init u) hd level rep full h rfl
  exact p.whole.runs p.count (p.result hd h.toPacked)

#print axioms machineWindow
#print axioms budget
#print axioms path
#print axioms Path.result
#print axioms runs

end CVPRelease.AuxRows
