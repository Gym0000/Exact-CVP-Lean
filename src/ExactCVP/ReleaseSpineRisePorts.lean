import ExactCVP.ReleaseSpineRiseHandoff

/-! # The physical result and exact instruction count from caller words alone -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

variable {hj : j < fs.length}

/-- The base of the current record before the pop. -/
def base (m : ℕ → ℤ) := (m 217).toNat - 6

/-- Expected contents of ports 177 through 179. This specification uses
the earlier numerator, denominator and index only on the auxiliary arm. -/
def targetWords (m : ℕ → ℤ) : List ℤ :=
  if 1 < m 218 then
    let a := base m - 6
    let q := target (SpineRAM.readInput m a) (m 205).toNat (m (a+3)).toNat
    [q.num,q.den,1]
  else [0,0,0]

def portWords (m : ℕ → ℤ) : List ℤ :=
  let a := base m
  [m a,m (a+1),m (a+2),m (a+3),m (a+4),m (a+5),m 205-m a] ++ targetWords m

def rawTicks (m : ℕ → ℤ) :=
  if 1 < m 218 then 26 + parentTicks (m 205).toNat (m (base m-6+3)).toNat else 31

theorem Step.base_eq (one : Step W d p fs j hj u v) : base u = top d j := by
  rw [base,one.ready.ptr,Int.toNat_natCast,SpineRAM.top_succ,Nat.add_sub_cancel]

theorem Step.earlier (one : Step W d p fs j hj u v) :
    targetWords u = [v 177,v 178,v 179] ∧ rawTicks u = ticks fs j := by
  unfold targetWords rawTicks
  rw [one.ready.count]
  cases j with
  | zero =>
    obtain ⟨num,den,mode⟩ := one.result.choice.original rfl
    rw [num,den,mode,ticks_zero]
    exact ⟨rfl,rfl⟩
  | succ i =>
    have lt : i < fs.length := by omega
    have addr : base u - 6 = top d i := by
      rw [one.base_eq,SpineRAM.top_succ,Nat.add_sub_cancel]
    have row := one.ready.rows i lt
    have idx := (SpineRAM.row_fields row).2.2.2.1
    obtain ⟨num,den,mode⟩ := one.result.choice.emit i rfl lt
    have on : (1 : ℤ) < ((i+1+1 : ℕ) : ℤ) := by omega
    simp only [ite_eq_left on, addr, SpineRAM.read_input row, one.ready.rank,
      idx, Int.toNat_natCast, num,den,mode,ticks,optTicks_succ lt]
    exact ⟨trivial,by omega⟩

theorem Step.raw (one : Step W d p fs j hj u v) (h : Schedule sq p fs b) :
    v 217 = u 217 - 6 ∧ v 218 = u 218 - 1 ∧
    v 176 = u 205 - v 170 ∧ WordsAt v 170 (portWords u) := by
  have rd := one.ready
  have ld := one.result.loaded
  have rank : v 176 = u 205 - v 170 := by
    rw [rd.rank,ld.start,ld.cols,Frame.cols,Nat.cast_sub (h.ctx hj).bounded]
  refine ⟨by rw [ld.ptr,rd.ptr,SpineRAM.top_succ]; omega,
    by rw [ld.count,rd.count]; omega,rank,?_⟩
  obtain ⟨start,num,den,idx,cut,flag⟩ := SpineRAM.row_fields (rd.rows j hj)
  simp only [portWords,one.base_eq,one.earlier.1,List.cons_append,List.nil_append,
    wordsAt_cons,wordsAt_nil,and_true]
  exact ⟨ld.start.trans start.symm, ld.num.trans num.symm, ld.den.trans den.symm,
    ld.index.trans idx.symm,ld.cut.trans cut.symm,ld.flag.trans flag.symm,
    by rw [rank,ld.start,start]⟩

/-- The same fixed fragment can be called with an arbitrary continuation.
No mathematical plan or index is used by the runtime count formula. -/
theorem physical (h : Schedule sq p fs b) (high : 257 ≤ d) (hj : j < fs.length)
    (rd : Ready d p fs (j+1) entry.mem) (live : entry.halted = false)
    (here : At P entry.pc (program entry.pc)) :
    let m := entry.mem
    let k := rawTicks m
    let E := writes
    let A := address d n (entry.pc+70)
    Runs (window d n b) text m (stepBound n) E
      (fun v => Ready d p fs j v ∧ WordsAt v 170 (portWords m)) ∧
    PrefixIn text m k E ∧
    ∃ z, Visit d b p fs j hj P entry z (entry.pc+70) ∧
      run P k entry = PMF.pure z ∧ z.pc = entry.pc+70 ∧ z.halted = false ∧
      z.mem 217 = m 217-6 ∧ z.mem 218 = m 218-1 ∧ z.mem 176 = m 205-z.mem 170 ∧
      WordsAt z.mem 170 (portWords m) ∧ Ready d p fs j z.mem ∧
      SameOutside E m z.mem ∧ z.time ≤ entry.time + timeBound n b A (stepBound n) ∧
      (∀ t ≤ k, ∀ e ∈ (run P t entry).support, Prefix d n b (entry.pc+70) entry z e) ∧
      ∀ t, run P (k+t) entry = run P t z := by
  intro m k E A
  obtain ⟨z,r,go⟩ := placed h high hj rd live
  have visit := go P here _ le_rfl
  have ex := visit.placed.exec
  have eq : k = ticks fs j := visit.one.earlier.2
  obtain ⟨ptr,cnt,rank,words⟩ := visit.one.raw h
  rw [eq]
  exact ⟨⟨z.mem,_,ex.path,ex.count,⟨r.ready,words⟩,ex.frame,ex.pre⟩,ex.pre,
    z,visit,ex.span.run,ex.pc,ex.live,ptr,cnt,rank,words,r.ready,ex.frame,visit.placed.time,
    fun _ ht _ he => visit.placed.resources ht he,visit.resume⟩

#print axioms base
#print axioms targetWords
#print axioms portWords
#print axioms rawTicks
#print axioms Step.raw
#print axioms physical

end CVPRelease.SpineRise
