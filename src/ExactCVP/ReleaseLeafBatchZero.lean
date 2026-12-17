import ExactCVP.ReleaseLeafBatchCoupling

/-! Boundary runs for zero count and a nonempty support in rank zero. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open LinftySVP.Algorithm (init)
open RationalChart
namespace Boundary

/-- No positive test, draw or high write. The only control transfer
exits the producer. The downstream scanner likewise performs no load. -/
theorem zero_count (b : J.Layout) (zero : J.k = 0) (h : J.Input s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered fullText) s.pc)) :
    ∃ y z, run P 13 s = PMF.pure y ∧ y.pc = J.pc+565 ∧
      run P 6 y = PMF.pure z ∧ run P 19 s = PMF.pure z ∧ z.pc = J.limit ∧
      read (15*d+r) z.mem = [] ∧ flat z.mem = [] ∧
      Chunks.Follows P y (List.replicate 6 none) ∧
      (∀ l, 256 < l → z.mem l = s.mem l) ∧
      z.time ≤ s.time+J.rate*19 ∧ ∀ more, run P (19+more) s = run P more z := by
  obtain ⟨v,paid,head⟩ := enter b h pc live code.first
  rw [zero] at head
  obtain ⟨y,off⟩ := leave b head
  have front : run P 13 s = PMF.pure y := by
    rw [show 13 = 10+3 from rfl,run_add,paid.returned,PMF.pure_bind,off.span.run]
  have out : y.pc = J.pc+565 := by rw [off.path.pc,loop_size,head.pc]
  have site : At P y.pc (fragment ctl (lowered scanText) y.pc) := by
    rw [out,← pc,← text_size]
    exact code.second
  have desc := off.ready.header
  have lim : J.dst+([] : List ℤ).length ≤ J.W.hi := by
    change J.dst+0 ≤ J.W.hi
    exact (Nat.le_add_right ..).trans J.room.1
  obtain ⟨m,e,_,args,obs⟩ := scan_exact b.high lim J.room.2.1 J.room.2.2.1
    (by simp [zero]) desc (wordsAt_nil _ _) (by simp)
  obtain ⟨z,mem,tail⟩ := pay e rfl off.path.live site (by rw [out,scan_size,Job.limit])
  have last : run P 6 y = PMF.pure z := tail.returned
  have full : run P 19 s = PMF.pure z := by
    rw [show 19 = 13+6 from rfl,run_add,front,PMF.pure_bind,last]
  have header : Header J.dst J.k (15*d+r) z.mem := mem.symm ▸ args
  refine ⟨y,z,front,out,last,full,by rw [tail.pc,scan_size,out,Job.limit],?_,?_,
    obs P y rfl off.path.live site,?_,?_,?_⟩
  · simp [read,header.count,zero]
  · simp [flat,header.count,zero]
  · intro l hi
    have old := paid.frame l (by rw [saveSet,mem_rg]; omega)
    have same := off.path.frame l (by simp; omega)
    exact (tail.frame _ (fun hit => hi.not_ge (scan_low hit).2)).trans (same.trans old)
  · have t := paid.cost
    have u : y.time ≤ v.time+J.rate*3 := by rw [J.rate_eq]; exact off.span.time
    have w : z.time ≤ y.time+J.rate*6 := tail.cost
    omega
  · intro more
    rw [run_add,full,PMF.pure_bind]

/-- One *nonempty* table containing the unique empty record. -/
def rankZero : Request 0 0 0 0 :=
  ⟨fun _ _ => Exact.zero,by decide,fun _ => Exact.zero,Exact.integer 1,1,0,0,
    [fun _ => 0],by decide,fun i => Fin.elim0 i⟩

theorem zero_valid (k pc : ℕ) : (packed rankZero k 0 0 pc).Valid := by
  refine ⟨packed_layout ..,by change 0 < Exact.integer 1; decide,by change 0 < (1 : ℕ); decide,?_,?_⟩
  · intro _ j
    exact Fin.elim0 j
  · constructor <;> intro i <;> exact Fin.elim0 i

private theorem empty_rows (xs : List (Row 0)) :
    xs = List.replicate xs.length (fun _ => 0) ∧ xs.flatMap vw = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    have eq : a = fun _ => 0 := funext fun j => Fin.elim0 j
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,ih.2]
    exact ⟨congrArg₂ List.cons eq ih.1,by simp [vw]⟩

theorem zero_post {J : Job 0 0 0 0} {τ : PMF (Exit (List (EndLeaf.Sample J.q)))}
    (b : J.Valid) (a : Coupled J P s τ) (x : Exit (List (EndLeaf.Sample J.q))) (hx : x ∈ τ.support) :
    x.value.length = J.k ∧ read 0 x.state.mem = List.replicate J.k (fun _ => 0) ∧
    flat x.state.mem = [] ∧ x.state.mem 219 = (J.dst : ℤ) ∧
    (∀ l, J.dst ≤ l → x.state.mem l = s.mem l) ∧
    ∃ y, run P 6 y = PMF.pure x.state ∧ Chunks.Follows P y (List.replicate 6 none) := by
  have done := a.complete b.layout hx
  have len : (project J.q x).value.length = J.k := done.length
  obtain ⟨rows,empty⟩ := empty_rows (project J.q x).value
  rw [len] at rows
  have size : x.value.length = J.k := by
    change (x.value.map _).length = J.k at len
    rwa [List.length_map] at len
  have endAt : J.stop = J.dst := by simp [Job.stop,Job.ptr]
  refine ⟨size,done.read.1.trans rows,done.read.2.trans empty,done.cursor.1.trans
    (congrArg Nat.cast endAt),?_,?_⟩
  · intro l hl
    have lo := b.layout.high
    have top := b.layout.tape
    have away : l ∉ area J 0 J.k := by
      simp only [area,Finset.mem_union,mem_rg]
      omega
    exact done.frame l away
  · obtain ⟨y,_,_,_,scan,_,_⟩ := done.path
    have log := scan.log
    rw [empty,show scanLog J.dst [] = List.replicate 6 none from rfl] at log
    have steps := scan.paid.returned
    rw [show J.k*(15*0+0) = 0 by simp,show scanTicks 0 = 6 from rfl] at steps
    exact ⟨y.state,steps,log⟩

/-- For every runtime count, both pointers stay at the same address.
The scan has only its three initial instructions and three exit steps. -/
theorem rank_zero (old : Memory) (k pc clock peak : ℕ) (tail : Program) :
    let J := packed rankZero k 0 0 pc
    let P := EndLeaf.Boundary.host pc fullText tail
    ∃ m, J.Input m ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      ∃ τ, Coupled J P s τ ∧ ∀ x ∈ τ.support,
        x.value.length = k ∧ read 0 x.state.mem = List.replicate k (fun _ => 0) ∧
        flat x.state.mem = [] ∧ x.state.mem 219 = (J.dst : ℤ) ∧
        (∀ l, J.dst ≤ l → x.state.mem l = old l) ∧
        ∃ y, run P 6 y = PMF.pure x.state ∧ Chunks.Follows P y (List.replicate 6 none) := by
  intro J P
  obtain ⟨m,h,_,_,dirty⟩ := packed_input rankZero k 0 0 pc old
  refine ⟨m,h,?_⟩
  intro s
  have b : J.Valid := zero_valid k pc
  obtain ⟨τ,a⟩ := coupled (s := s) b h rfl rfl (EndLeaf.Boundary.host_at pc fullText tail)
  refine ⟨τ,a,fun x hx => ?_⟩
  obtain ⟨len,rows,words,ptr,same,scan⟩ := zero_post b a x hx
  exact ⟨len,rows,words,ptr,fun l hl => (same l hl).trans (dirty l hl),scan⟩

#print axioms zero_count
#print axioms rank_zero
end Boundary

end CVPRelease.LeafBatch
