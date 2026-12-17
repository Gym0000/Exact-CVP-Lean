import ExactCVP.ReleaseAuxCode

/-! # A paid 5013-instruction implementation of the actual conditional emission -/
namespace CVPRelease.AuxSeal

open AuxEntry (Job Valid Input)
open LinftySVP.Algorithm (Program State Memory)
open Spec (Coeff)
open ForestLoop (Batch cursor)
open FlagImage (Stage)
open SpineLaw (Rows)
open CVPRelease.Flow (Exit)
open EmitCast (lowerRows)
open TabAllocate (output capacity)

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {s a z v u : State} {P : Program}

structure Return (ok : Valid j) (s : State) (xs : Rows j.cur.cols) (z : State) : Prop where
  pc : z.pc = s.pc+5013
  live : z.halted = false
  anchor : z.mem 159 = s.mem 159
  prior : ∀ i, 257 ≤ i → i < j.free → z.mem i = s.mem i
  count : z.mem 41 = (xs.length:ℤ)
  data : ∃ r : ℕ, z.mem 218 = (r:ℤ) ∧ 265 ≤ r ∧ r + xs.length*j.cur.cols ≤ cursor z ∧
    Edge.TableAt z.mem r xs.get
  free : z.mem 113 = (cursor z:ℤ)
  clean : Guest.Clean (cursor z) z.mem
  advance : j.free ≤ cursor z
  cap : cursor z ≤ last ok
  ordered : xs = lowerRows ((problem ok).select (AppendRoots.readback j.rank z.mem))

theorem result {xs : Rows j.rank} (made : Built ok P s v) (pc : v.pc = s.pc+1353)
    (done : AuxFinish.Done (Batch.fromArgs (args ok)) (problem ok) v.mem
      (step ok) (v.pc+3660) xs z) :
    Return ok s (lowerRows xs) z := by
  obtain ⟨G,lo,_,act⟩ := done.actual
  have top : cursor z = G + capacity (AppendRoots.readback j.rank z.mem).length j.rank :=
    Int.ofNat_inj.mp (done.free.symm.trans act.free)
  have nlow : j.free ≤ (Batch.fromArgs (args ok)).base := (base ok).trans (Nat.le_add_right ..)
  have gle := nlow.trans ((Nat.le_add_right ..).trans lo)
  have sz : xs.length ≤ (AppendRoots.readback j.rank z.mem).length := by
    rw [done.ordered];exact TabSelect.answer_le ..
  have len : (lowerRows xs).length = xs.length := List.length_map _
  refine ⟨by rw [done.pc_eq,pc],done.live,
    (done.kept.stable _ (by decide) (by decide)).trans made.keep.1,
    fun i l r => (done.kept.old i l (r.trans_le nlow)).trans (made.keep.2 i l r),
    by rw [len];exact done.count,?_,done.free,done.clean,?_,done.limit,
    congrArg lowerRows done.ordered⟩
  · let r := output G (AppendRoots.readback j.rank z.mem).length j.rank
    have p : z.mem 218 = (r:ℤ) := act.ptr
    have sub : G ≤ r := by unfold r output TabAllocate.dense;omega
    refine ⟨r,p,ok.layout.front.trans (gle.trans sub),?_,?_⟩
    · rw [len,top,← TabAllocate.top_eq,TabAllocate.top]
      have eq : j.cur.cols = j.rank := j.rank_eq
      exact Nat.add_le_add_left (Nat.mul_le_mul sz eq.le) _
    · have cells := done.cells
      rw [p,Int.toNat_natCast] at cells
      exact AuxEntry.table_reindex (EmitCast.rank j.cur.cols).symm cells
  · rw [top];exact gle.trans (Nat.le_add_right ..)

theorem execute (ok : Valid j) (input : Input j s)
    (site : Guest.Placed P s.pc (program s.pc)) :
    let ans := SpineLaw.recorded RecPlan.fair j.A j.t (SpineLaw.confidence n)
      j.parent j.cur (SpineLaw.erase j.xs)
    ∃ μ, Stage P s (price ok P.length s.pc) ans (Return ok s) μ ∧
      μ.map (fun e => TrimRAM.readRows j.cur.cols e.state.mem) = ans := by
  intro ans
  unfold program at site
  obtain ⟨v,pre,pc,built⟩ := build ok input (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [prelude_length,← pc] at tail
  obtain ⟨ν,run⟩ := built.walk pre.live tail
  rw [pc] at run
  obtain ⟨μ,all⟩ := run.before pre
  have norm : ∀ e ∈ μ.support, Return ok s (lowerRows e.value) e.state := by
    intro e he
    have h := (all.post e he).1
    rw [← pc] at h
    exact result built pc h
  let f := @lowerRows j.cur.cols
  let out := μ.map fun e => Exit.mk (f e.value) e.state e.ticks
  have stage : Stage P s (price ok P.length s.pc) ans (Return ok s) out := by
    refine ⟨all.segment.map f,?_,?_⟩
    · exact (PMF.map_comp ..).trans ((PMF.map_comp Exit.value μ f).symm.trans
        ((congrArg (PMF.map f) all.law).trans (law ok)))
    · intro e he
      obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
      exact ⟨norm d hd,(all.post d hd).2⟩
  refine ⟨out,stage,Eq.trans ?_ stage.law⟩
  apply CVPRelease.Repeat.map_on
  intro e he
  obtain ⟨r,pr,_,_,rows⟩ := (stage.post e he).1.data
  have count := (stage.post e he).1.count
  rw [TrimRAM.readRows,pr,count,Int.toNat_natCast,Int.toNat_natCast]
  refine Eq.trans ?_ (List.ofFn_get e.value)
  exact congrArg List.ofFn (funext fun i => funext (rows i))

#print axioms result
#print axioms execute
end CVPRelease.AuxSeal
