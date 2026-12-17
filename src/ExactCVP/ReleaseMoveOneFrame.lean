import ExactCVP.ReleaseMoveOnePhysical

/-! # The caller frame, observable tape and additive time on the same return -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State run WellFormed space)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Plan)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {plan : Plan m n}
  {ν : PMF (Exit (Coeff n))} {τ : Cost} {j : Exit (Coeff n)}
  {y : Exit (NetTape.Tape n h)} {active : Bool}

theorem Local.result (g : Local H S v o n active ν) (hj : j ∈ ν.support) :
    IssuedClip.Skipped H S v j.state o n active ∧ j.ticks = IssuedClip.skipTicks n active ∧
    j.value = 0 ∧ Issued.read n j.state.mem = none := by
  obtain ⟨t,f,rfl⟩ := g
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hj
  refine ⟨f,rfl,f.result.value,?_⟩
  change Issued.read n t.mem = none
  simp [Issued.read,Decode.observe,f.result.flag]

/-- The issued call may erase parser cells or partly fill the coefficient
table. Its write frame still excludes every old word below the zero target. -/
theorem Dispatch.frame (d : Dispatch H S v P b o u h e X A τ plan ν) (hj : j ∈ ν.support) :
    j.state.mem 214 = (o : ℤ) ∧
    ∀ i, 258 ≤ i → i < z P n h → i ∉ rg o n → j.state.mem i = v.mem i := by
  have branch := d.branch
  cases plan with
  | padding | rejected =>
    obtain ⟨f,_,_,_⟩ := Local.result branch hj
    refine ⟨f.result.ptr,fun i _ _ ho => f.frame i ?_⟩
    rw [mem_rg] at ho
    rw [IssuedClip.mem_local]
    omega
  | ask c =>
    obtain ⟨a,μ,ξ,_,mem,_,g,rfl⟩ := (show Called .. from branch)
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    refine ⟨(g.result ht).1.finished.sources.dest,?_⟩
    intro i hi lt out
    obtain ⟨_,_,eq₂,eq₃⟩ := order P m n h
    exact (g.high ht i (by omega) (by rw [mem_rg]; omega)
      (by rw [mem_rg]; omega) out (.inl (by omega))).trans (congrArg (fun a : Memory => a i) mem)

theorem Bridge.high (f : Bridge H S s P b o u e X A y v)
    (d : Dispatch H S v P b o u h e X A τ plan ν) (hj : j ∈ ν.support)
    (i : ℕ) (hi : 258 ≤ i) (lt : i < z P n h) (out : i ∉ rg o n) :
    j.state.mem i = y.state.mem i :=
  ((d.frame hj).2 i hi lt out).trans ((untouched f.paid.frame).2.2.2 i (by omega))

theorem Bridge.stored (f : Bridge H S s P b o u e X A y v)
    (d : Dispatch H S v P b o u h e X A τ plan ν) (hj : j ∈ ν.support) :
    TapeRAM.Resident j.state.mem P y.value := by
  intro i
  have := f.ready.arena.high
  have := f.ready.arena.outputEnd
  have bound : i.val < NetTape.length n h := i.isLt
  exact (f.high d hj (P+i.val) (by omega)
    (by unfold z MoveInit.next MoveInit.q MoveInit.r; omega)
    (by rw [mem_rg]; omega)).trans (f.draw.stored.2 i)

theorem Bridge.observe (f : Bridge H S s P b o u e X A y v)
    (d : Dispatch H S v P b o u h e X A τ plan ν) (hj : j ∈ ν.support) :
    Draw.observe P (NetTape.length n h) j.state = y.value := by
  funext i
  rw [Draw.observe,f.stored d hj i]
  cases y.value i <;> decide

/-- Both the request and the reply can be interpreted from the final state. -/
def sample (P n h : ℕ) (t : State) : NetTape.Tape n h := Draw.observe P (NetTape.length n h) t

def request (P h : ℕ) (A : Basis m n) (t : State) :=
  NetTape.prepare A h (sample P n h t)

/-- A single finite frame for all tapes, including the unused part above
the actual wire. The high interval is half-open. -/
def changes (P o h : ℕ) (A : Basis m n) :=
  rg 0 258 ∪ rg o n ∪ rg P (limit P h A - P)

structure Result (S : Program) (s : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (j : Exit (Coeff n)) : Prop where
  pc : j.state.pc = s.pc + (code s.pc S).length
  live : j.state.halted = false
  well : WellFormed j.state
  time : j.state.time ≤ s.time + cost S τ A X e P h s.pc o u
  peak : j.state.peak ≤ s.peak + 2*cost S τ A X e P h s.pc o u
  pointer : j.state.mem 214 = (o : ℤ)
  output : j.value = IssuedClip.output n j.state.mem
  row : Edge.RowAt j.state.mem o j.value
  tape : TapeRAM.Resident j.state.mem P (sample P n h j.state)
  high : ∀ i, 258 ≤ i → i < P → i ∉ rg o n → j.state.mem i = s.mem i
  left : Edge.TableAt j.state.mem b X
  clean : Guest.Clean (IssuedClip.nextBank (p P m n h) (request P h A j.state)) j.state.mem
  tail : Guest.Clean (limit P h A) j.state.mem
  frame : SameOutside (changes P o h A) s.mem j.state.mem

theorem Run.result (g : Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    Result S s P b o u h e X A τ j := by
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s _ g.well
    (g.segment.physical _ hj)
  obtain ⟨y,v,ξ,t,f,d,ht,rfl⟩ := g.path hj
  obtain ⟨pc,live,well,time,_,value,row,_,_,_,clean⟩ := d.delivered.valid t ht
  have last : t.state.pc = s.pc + (code s.pc S).length := by
    rw [pc,f.pc,IssuedClip.dispatch_length,length]
    omega
  have tm : t.state.time ≤ s.time + cost S τ A X e P h s.pc o u := by
    rw [f.pc] at time
    have := f.time
    have := f.draw.time
    unfold cost serviceCost
    omega
  have obs : sample P n h t.state = y.value := f.observe d ht
  have final := f.stored d ht
  have tail : Guest.Clean (limit P h A) t.state.mem :=
    fun i hi => clean i ((next_le P A g.full y.value).trans hi)
  obtain ⟨low,eq₁,eq₂,eq₃⟩ := order P m n h
  have hi (i : ℕ) (lo : 258 ≤ i) (lt : i < P) (out : i ∉ rg o n) : t.state.mem i = s.mem i :=
    (f.high d ht i lo (by omega) out).trans (f.draw.preserved.2 i (by omega) (.inl lt))
  simp only [Exit.after] at peak ⊢
  refine ⟨last,live,well,tm,by change t.state.peak ≤ _; omega,(d.frame ht).1,value,row,obs.symm ▸ final,hi,?_,
    by rw [request,obs]; exact clean,tail,?_⟩
  · intro i j
    have ij := Edge.row_mem b i j
    have sep := Finset.disjoint_left.mp g.entry.arena.apart ij
    rw [mem_rg] at ij
    have := g.entry.arena.sourceHigh
    have := g.entry.arena.sourceEnd
    exact (hi _ (by omega) (by omega) sep).trans (g.entry.left i j)
  · intro i away
    simp only [changes,Finset.mem_union,mem_rg] at away
    by_cases lt : i < P
    · exact hi i (by omega) lt (by rw [mem_rg]; omega)
    · exact (tail i (by omega)).trans (g.entry.free i (by omega)).symm

#print axioms Run.result

end CVPRelease.MoveOne
