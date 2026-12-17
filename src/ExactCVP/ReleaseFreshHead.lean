import ExactCVP.ReleaseFreshForest

/-! # Fresh uniform shear in each invocation, after sharing only valid data -/
namespace CVPRelease.FreshForest
open LinftySVP.Algorithm (Memory State Program)
open ForestLoop (Batch cursor Turn Ready Frame)
open TreeHead (Args Entry keyed Delivery)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)
open FlagImage (Stage)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)

variable {D c : ℕ}

def pre (mode : Bool) (pc : ℕ) :=
  if mode then TreeHead.Cached.image pc else TreeHead.image pc

def offset (mode : Bool) := if mode then 273 else 130

def tables (mode : Bool) (t : Batch) (a : Args) (c : ℕ) :=
  if mode then TreeHead.Cached.bases a t.d t.r c else a.bases t.d t.r

def prepareTime (mode : Bool) {t : Batch} (a : Args) (q : Request t.d t.r D c) (pc : ℕ) :=
  if mode then TreeHead.Cached.stepBound a q + TreeHead.Cached.polynomial a q pc
  else TreeHead.stepBound a q + TreeHead.polynomial a q pc

variable {t : Batch} {b : Ports} {q : Request t.d t.r D c} {mode : Bool}
    {old : Memory} {s v z : State} {left step : ℕ} {xs : List t.Row}
    {P : Program} {a : Args} {M : Maps (15*t.d) t.r}

theorem pre_length (mode : Bool) (pc : ℕ) : (pre mode pc).length = offset mode+35 := by
  cases mode
  · exact TreeHead.image_length pc
  · exact TreeHead.Cached.image_length pc

def job (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :=
  LeafPorts.job (keyed q M) (tables mode t a c) a.k (pc+offset mode)

structure Out (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (s : State) (M : Maps (15*t.d) t.r) (v : State) : Prop
    extends TreeHead.Kept a q M s.mem v.mem where
  pc : v.pc = s.pc + (offset mode + 35)
  live : v.halted = false
  valid : (job mode t a q s.pc M).Valid
  input : (job mode t a q s.pc M).Input v.mem
  rest : ∀ i, 140 ≤ i → i < 160 → v.mem i = s.mem i
  tail : ∀ i, (tables mode t a c).free ≤ i → v.mem i = s.mem i

theorem prepared (e : Entry a q s.mem) (high : 265 ≤ a.p)
    (chart : if mode then TreeHead.Cached.Chart a q s.mem else
      a.rows + c*(2+2*t.n) ≤ a.p ∧ WordsAt s.mem a.rows q.base.leaf.problem.rows ∧
      (c = 0 ∨ t.d = 0 ∨ t.r = 0))
    (live : s.halted = false) (site : Guest.Placed P s.pc (pre mode s.pc)) :
    ∃ μ, Stage P s (prepareTime (t:=t) mode a q s.pc)
      (CVP.Poisson.uniform (Maps (15*t.d) t.r)) (Out mode t a q s) μ := by
  have lo : 265 ≤ (a.draw t.d t.r).p := high
  have grow := TreeHead.Cached.grow a t.d t.r
  cases mode
  · simp only [Bool.false_eq_true,ite_false] at chart
    obtain ⟨ret,joint,_⟩ := TreeHead.release e chart.1 chart.2.1 chart.2.2 live site
    refine ⟨_,joint.stage.segment,joint.stage.law,?_⟩
    intro y hy
    obtain ⟨out,time⟩ := joint.stage.post y hy
    refine ⟨⟨out.toKept,out.pc,out.live,out.valid,out.input,?_,?_⟩,time⟩
    · intro i l u
      apply out.frame
      simp only [TreeHead.writes,Finset.mem_union,TreeHead.mem_save,MatrixDraw.mem_writes,
        TreeHead.mem_wire,LeafPorts.mem_writes]
      omega
    · intro i hi
      change (a.draw t.d t.r).next ≤ i at hi
      exact out.frame i (by rw [TreeHead.high_writes (by omega)];change ¬(_ ∧ i < (a.draw t.d t.r).next);omega)
  · simp only [ite_true] at chart
    obtain ⟨ret,times,joint,_⟩ := TreeHead.Cached.release e chart live site
    refine ⟨_,joint.stage.segment,joint.stage.law,?_⟩
    intro y hy
    obtain ⟨out,time⟩ := joint.stage.post y hy
    refine ⟨⟨out.toKept,out.pc,out.live,out.valid,out.input,?_,?_⟩,time⟩
    · intro i l u
      apply out.frame
      simp only [TreeHead.Cached.writes,TreeHead.Cached.restWrites,Finset.mem_union,
        TreeHead.mem_save,MatrixDraw.mem_writes,TreeHead.mem_wire,LeafPorts.mem_writes,
        TreeHead.Cached.mem_setup,TreeHead.Cached.rowWrites,ShearRAM.batchWrites,ShearRAM.mem_footprint]
      omega
    · intro i hi
      change (TreeHead.Cached.bases a t.d t.r c).free ≤ i at hi
      have limit : (a.draw t.d t.r).next ≤ (TreeHead.Cached.bases a t.d t.r c).free :=
        Nat.le_add_right ..
      exact out.frame i (by rw [TreeHead.Cached.high_writes (by omega)];omega)

theorem execute (src : Shared mode t b q old) (h : Ready t old step (left+1) xs s)
    (site : Guest.Placed P s.pc (pre mode s.pc)) :
    let a := args t b (cursor s) xs.length (left+1)
    ∃ μ, Stage P s (prepareTime (t:=t) mode a q s.pc)
      (CVP.Poisson.uniform (Maps (15*t.d) t.r)) (Out mode t a q s) μ := by
  intro a
  obtain ⟨e,ch⟩ := activate src h
  apply prepared e h.positive _ h.live site
  unfold Chart at ch
  cases mode
  · exact ch
  · have data : TreeHead.Cached.Chart (args t b (cursor s) 0 0) q s.mem := ch
    exact ⟨data.high,data.room,data.lines,data.targets⟩

#print axioms pre
#print axioms pre_length
#print axioms prepared
#print axioms execute
end CVPRelease.FreshForest
