import ExactCVP.ReleasePeelRAMOnline

/-! # The three independent stopping boundaries -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

variable {a : Source} {B k : ℕ} {v : Mem} {W : Window} {P : Image} {s z : CPU}

theorem zero_quota (a : Source) : answer a 0 = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (answer_le a 0))

theorem empty_descend (hu : a.u = 0) (i : ℕ) :
    traffic a i = 0 ∧ (descend a i).u = 0 := by
  have le := traffic_le a i
  omega

theorem empty (hu : a.u = 0) (B : ℕ) : answer a B = [] := by
  have noRows : (bottom a).u = 0 := (empty_descend hu a.j).2
  have side : ∀ i, (bottom a).table.side i = false := by
    intro i
    have lt : i.val < (bottom a).u := i.isLt
    omega
  rw [← List.length_eq_zero_iff,(answer_bottom a B).2,LayerInit.count,LayerJoin.topHits,
    RootPass.no_pairs _ side]
  rfl

theorem empty_free (hu : a.u = 0) (B : ℕ) :
    firstFree a B = a.p + (a.j+1)*a.n + B*(a.n+4) := by
  obtain ⟨sum,rows⟩ := empty_descend hu a.j
  rw [free_eq,sum,show (bottom a).u = 0 from rows,Nat.succ_mul a.j a.n]
  omega

theorem Output.empty_rows (o : Output a B v) (hu : a.u = 0) :
    v 212 = 0 ∧ v 204 = (B : ℤ) ∧
    v 115 = ((a.p + (a.j+1)*a.n + B*(a.n+4) : ℕ) : ℤ) := by
  rw [o.count,o.left,o.free,empty_free hu,empty hu]
  simp

theorem Output.zero (o : Output a 0 v) :
    v 212 = 0 ∧ v 204 = 0 ∧ v 110 = v 111 ∧ v 111 = v 115 := by
  have eq := o.layout
  rw [o.count,o.left,zero_quota]
  simp at eq
  exact ⟨rfl,rfl,eq.1.symm,eq.2.symm⟩

/-- No positive branch is taken. It still costs three instructions to
exit and two to load B, even if the old register 204 was already correct. -/
theorem SplitRun.zero_depth (r : SplitRun W P a B s z k) (level : a.j = 0) :
    ∃ y q w t, execute P 3 s = PMF.pure y ∧ execute P 5 s = PMF.pure q ∧
      y.mem = s.mem.update ctl 1 ∧ q.pc = s.pc+475 ∧ q.mem 204 = (B : ℤ) ∧
      LayerInit.RootLinked P q a B w z t ∧ k = 5 + (LayerInit.ticks a.u+t) := by
  obtain ⟨y,q,w,l,t,mid,top,_,site,_,len⟩ := r.parts
  rw [bottom_zero level] at top len
  cases mid.history with
  | done _ _ run mem =>
    exact ⟨y,q,w,t,run,LayerJoin.follow run top.copy.span.run,mem,site,top.quota,top.call,
      by rw [len,finishTicks]; omega⟩
  | more step _ =>
    have pos := step.on
    rw [step.start.input.level,level] at pos
    omega

/-- With zero depth, the formula still counts a possible burst larger
than the entire input, at the original source pointers. -/
theorem Output.direct (o : Output a B v) (level : a.j = 0) :
    v 110 = ((a.top B).newX : ℤ) ∧
    v 115 = ((a.p+a.n+8*a.u+B*(a.n+4) : ℕ) : ℤ) ∧
    v 212 = (LayerInit.count a B : ℤ) ∧
    WordsAt v (a.top B).newX (cw (LayerJoin.last a.table B)) := by
  have words := o.words
  rw [dest,bottom_zero level,answer_zero level] at words
  rw [o.base,dest,o.free,firstFree,bottom_zero level,Source.root_cells,o.count,answer_length level]
  exact ⟨rfl,rfl,rfl,words⟩

theorem no_cells (hu : a.u = 0) (hn : a.n = 0) {q : ℕ} (high : 256 < q) :
    q ∉ writes a B := by
  have zero : (bottom a).u = 0 := (empty_descend hu _).2
  have dim : (bottom a).n = 0 := (bottom_dim a).trans hn
  have ptr : (bottom a).p = a.p := by
    rw [bottom,drift,(empty_descend hu a.j).1,hn]
    simp
  have base : ((bottom a).top B).hits = a.p := by
    change (bottom a).p + (bottom a).n + (bottom a).u + (bottom a).u +
      (bottom a).u + (bottom a).u = a.p
    rw [ptr,dim,zero]
    simp
  intro hit
  have act := root_active high (base.le.trans (writes_high high hit).1) hit
  have lane : ((bottom a).top B).newX = ((bottom a).top B).temp + 4*(bottom a).u := rfl
  rw [Active,empty hu,List.length_nil,lane,zero,hn] at act
  omega

theorem SplitRun.no_cells (r : SplitRun W P a B s z k) (hu : a.u = 0) (hn : a.n = 0) :
    ∀ j ≤ k, ∀ y ∈ (execute P j s).support, ∀ q > 256, y.mem q = s.mem q :=
  fun j hj y hy q high => r.saved j hj y hy q (PeelRAM.no_cells hu hn high)

#print axioms zero_quota
#print axioms empty
#print axioms Output.zero
#print axioms Output.direct
#print axioms SplitRun.zero_depth
#print axioms SplitRun.no_cells

end CVPRelease.PeelRAM
