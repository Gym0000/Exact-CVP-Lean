import ExactCVP.ReleaseMatrixDrawCode

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open RouteKeysRAM (addressWidth)

structure Shape (a : Params) (v : Memory) : Prop extends TapeRAM.Args v a.p a.area where
  zero : v 20 = 0
  one : v 21 = 1
  stride : v 23 = a.n
  square : v 24 = a.cells

structure Args (a : Params) (v : Memory) : Prop where
  dim : v 210 = a.d
  cols : v 211 = a.m
  level : v 212 = ((a.j+1 : ℕ) : ℤ)
  tape : v 213 = a.p
  shear : v 214 = a.square
  diag : v 215 = a.diag
  raw : v 216 = a.raw

structure Prepared (a : Params) (v : Memory) : Prop where
  writer : TapeRAM.Args v a.p a.area
  builder : Args a v
  saved : Pointers a v

variable {a : Params} {v u : Memory}

theorem shape_ok (high : 257 < a.p) (h : Input a v) :
    Pilot.B.DrawBlock a.window shapeOps v shapeRegs (Shape a) := by
  have endp : a.window.hi = a.p+2*a.area+a.cells+a.n := a.next_eq
  unfold Params.n Params.rows at endp
  have wd := addressWidth (W := a.window) (p := a.d) (by omega)
  have wm := addressWidth (W := a.window) (p := a.m) (by omega)
  have wp := addressWidth (W := a.window) (p := a.p) (by omega)
  have scale := address_word (w := a.window) (i := 15*a.d) (by omega)
  have stride := address_word (w := a.window) (i := 15*a.d+a.m) (by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at stride
  rw [Nat.cast_mul,Nat.cast_ofNat] at scale
  have one : 1 ≤ (a.window.env 0).width := address_word (i := 1) (by omega)
  have amt : bits 15 ≤ (a.window.env 0).width := address_word (i := 15) (by omega)
  constructor
  · simp [shapeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.cols,h.free,wd,wm,wp,scale,stride,amt,one]
    omega
  · simp [shapeOps,writesIn,Named.Op.lower,writeAddress,shapeRegs]
  · refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [shapeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      h.dim,h.cols,h.free,Params.cells,Params.n,Params.rows,Params.area]

theorem arg_ok (high : 257 < a.p) (h : Input a v) (r : Shape a v) :
    Pilot.B.DrawBlock a.window argOps v argRegs (Args a) := by
  have endp : a.window.hi = a.p+2*a.area+a.cells+a.n := a.next_eq
  have hn : a.n ≤ a.window.hi := by omega
  have wd := addressWidth (W := a.window) (p := a.d) (by unfold Params.n Params.rows at hn; omega)
  have wm := addressWidth (W := a.window) (p := a.m) (by unfold Params.n at hn; omega)
  have wj : addressBits a.j ≤ (a.window.env 0).width :=
    data_word (w := a.window) (z := (a.j : ℤ))
      ((Setup.size_self a.j).trans (by change _ ≤ a.j+1+16; omega))
  have wc := address_word (w := a.window) (i := a.cells) (by omega)
  have wa := address_word (w := a.window) (i := a.area) (by omega)
  have wp := addressWidth (W := a.window) (p := a.p) (by omega)
  have ws := address_word (w := a.window) (i := a.p+a.area) (by omega)
  have wq := address_word (w := a.window) (i := a.p+a.area+a.cells) (by omega)
  have wn := address_word (w := a.window) hn
  simp only [Params.area,Params.cells,Params.n,Params.rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at wa wc ws wq wn
  have one : 1 ≤ (a.window.env 0).width := address_word (i := 1) (by omega)
  constructor
  · simp [argOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.cols,h.level,r.zero,r.one,r.base,r.len,r.stride,r.square,
      wd,wm,wj,wp,wa,wc,ws,wq,wn,one]
    omega
  · simp [argOps,writesIn,Named.Op.lower,writeAddress,argRegs,mem_rg]
  · constructor <;> simp [argOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      h.dim,h.cols,h.level,r.zero,r.one,r.base,r.len,r.stride,r.square,
      Params.raw,Params.diag,Params.square]

theorem save_ok (high : 257 < a.p) (r : Shape a v) (g : Args a v) :
    Pilot.B.DrawBlock a.window saveOps v saveRegs (Pointers a) := by
  have endp : a.window.hi = a.raw+a.area := rfl
  have raw : a.raw = a.diag+a.n := rfl
  have diag : a.diag = a.square+a.cells := rfl
  have sq : a.square = a.p+a.area := rfl
  have wa := address_word (w := a.window) (i := a.area) (by omega)
  simp only [Params.area,Params.rows,Nat.cast_mul,Nat.cast_ofNat] at wa
  constructor
  · simp [saveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,r.zero,r.len,g.tape,g.shear,g.diag,g.raw,wa]
    repeat' apply And.intro
    all_goals first | exact addressWidth (by omega) | omega
  · simp [saveOps,writesIn,Named.Op.lower,writeAddress,saveRegs]
  · constructor <;> simp [saveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      r.zero,r.len,g.tape,g.shear,g.diag,g.raw,Params.next]

theorem Args.frame {E : Finset ℕ} (h : Args a v) (fr : SameOutside E v u)
    (safe : ∀ q, 210 ≤ q → q ≤ 216 → q ∉ E) : Args a u :=
  ⟨(fr _ (safe _ (by decide) (by decide))).trans h.dim,
   (fr _ (safe _ (by decide) (by decide))).trans h.cols,
   (fr _ (safe _ (by decide) (by decide))).trans h.level,
   (fr _ (safe _ (by decide) (by decide))).trans h.tape,
   (fr _ (safe _ (by decide) (by decide))).trans h.shear,
   (fr _ (safe _ (by decide) (by decide))).trans h.diag,
   (fr _ (safe _ (by decide) (by decide))).trans h.raw⟩

theorem setup_exact (high : 257 < a.p) (h : Input a v) :
    ∃ u, ExactRun a.window setup v u 20 setupRegs ∧ Prepared a u := by
  have first := shape_ok high h
  have e := ExactRun.ofBlock shapeOps first.safe first.writes
  have same : Input a (evalBlock shapeOps v) :=
    ⟨(e.frame _ (by decide)).trans h.dim,(e.frame _ (by decide)).trans h.cols,
     (e.frame _ (by decide)).trans h.level,(e.frame _ (by decide)).trans h.free⟩
  have r := first.result
  have second := arg_ok high same r
  have f := ExactRun.ofBlock argOps second.safe second.writes
  have copy : Shape a (evalBlock argOps (evalBlock shapeOps v)) :=
    ⟨r.toArgs.frame f.frame (by decide) (by decide),(f.frame _ (by decide)).trans r.zero,
     (f.frame _ (by decide)).trans r.one,(f.frame _ (by decide)).trans r.stride,
     (f.frame _ (by decide)).trans r.square⟩
  have last := save_ok high copy second.result
  have g := ExactRun.ofBlock saveOps last.safe last.writes
  have er := e.enlarge (show shapeRegs ⊆ setupRegs by decide)
  have fr := f.enlarge (show argRegs ⊆ setupRegs by decide)
  have gr := g.enlarge (show saveRegs ⊆ setupRegs by decide)
  refine ⟨_,er.seq (fr.seq gr),copy.toArgs.frame g.frame (by decide) (by decide),
    second.result.frame g.frame ?_,last.result⟩
  intro q lo hi
  simp only [saveRegs,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem setup_runs (high : 257 < a.p) (h : Input a v) :
    Runs a.window setup v 20 setupRegs (Prepared a) := by
  obtain ⟨_,e,r⟩ := setup_exact high h
  exact e.runs r

end CVPRelease.MatrixDraw
