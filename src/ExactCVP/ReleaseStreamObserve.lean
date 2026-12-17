import ExactCVP.ReleaseStreamPrefix

/-! # The joint law of the basis, grid and ordered table at a real halt -/
namespace CVPRelease.StreamPrefix
open LinftySVP.Algorithm (Program State Memory init loadBits run run_add run_one execute
  step_halt run_halted)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open LargeGate (Main)
open StreamGate (compile first samples read MemoryAt)

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {c : Schedule} {S Z : Program} {ρ δ : ℝ} {tail : Main} {s : State} {U : Cost}

/-- Only the large case halts at the observation point. Small ranks
continue all the way to a public CVP coefficient answer. -/
def stop : Main := fun _ _ _ _ => [.halt]
def program (c : Schedule) (S : Program) := compile stop c S []

theorem length (c : Schedule) (S : Program) :
    (program c S).length = 3929 + 32*S.length := by
  rw [program,StreamGate.length,stop]
  simp only [List.length_cons,List.length_nil]
  omega

theorem fetch (c : Schedule) (S : Program) :
    (program c S)[first S]? = some .halt :=
  placement stop [] c S 0 (by simp [stop])

def observe (A : Basis m n) (y : Result n) :=
  (replay A y.1 n,GridSolve.widths (replay A y.1 n).basis,y.2)

theorem read_eq (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (r : StreamGate.Ready c A t x us s) :
    read m n s.mem = observe A (x,us) := by
  obtain ⟨a,memory⟩ := StreamGate.memory full hn r
  have rep := GramRebase.at_stage t x full n
  have mat : (GreedyMachine.read m n s.mem).basis = (replay A x n).basis := by
    ext i j
    change GramInteger.unscale (s.mem 243)
      (fun r : Fin m => s.mem ((s.mem 244).toNat+j.val*m+r.val)) i = _
    rw [memory.head.den,memory.head.cols,Int.toNat_natCast]
    have rows : (fun r : Fin m => s.mem (a.cols+j.val*m+r.val)) =
        GramRebase.current A t x n j := funext (memory.columns j)
    rw [rows,GramScale.divide rep.pos (rep.point j)]
    rfl
  have change : (GreedyMachine.read m n s.mem).change = (replay A x n).change := by
    ext i j
    change s.mem ((s.mem 245).toNat+i.val*n+j.val) = _
    rw [memory.head.change,Int.toNat_natCast]
    exact memory.change i j
  have swaps : (GreedyMachine.read m n s.mem).swaps = (replay A x n).swaps :=
    (InputBounds.swaps_zero A x n).symm
  have firstEq : GreedyMachine.read m n s.mem = replay A x n := by
    change CVPBase.LLLState.mk (GreedyMachine.read m n s.mem).basis
      (GreedyMachine.read m n s.mem).change (GreedyMachine.read m n s.mem).swaps = _
    rw [mat,change,swaps]
  refine Prod.ext firstEq (Prod.ext memory.grid ?_)
  change samples n s.mem = us
  rw [samples,memory.ptr,memory.length,Int.toNat_natCast,Int.toNat_natCast]
  apply List.ext_getElem (MoveStream.read_length ..)
  intro i _ hi
  rw [MoveStream.read_get _ _ _ _ _ hi]
  exact funext (memory.rows ⟨i,hi⟩)

def halted (v : Exit (Result n)) := v.state.advance 1 v.state.pc v.state.mem true

theorem observed (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (hc : 100000 ≤ c.q) (main : Regime.main c n = true)
    (hs : Spec.ExactSVP S ρ) {k : ℕ}
    (fuel : work stop c S (Rect.cost hs) n (cvpBits A t).length + 1 ≤ k) :
    let μ := execute (program c S) (cvpBits A t) k
    (μ.map fun z => read m n z.mem) = (law c S (Rect.cost hs) A).map (observe A) ∧
      ∀ z ∈ μ.support, z.halted = true ∧ z.pc = first S ∧
      z.time ≤ work stop c S (Rect.cost hs) n (cvpBits A t).length + 1 ∧
      ∃ y ∈ (law c S (Rect.cost hs) A).support,
        read m n z.mem = observe A y ∧ ∃ a, MemoryAt c A t y.1 y.2 a z.mem := by
  intro μ
  have pos := (by decide : 0 < 4).trans_le (Regime.runs_iff.mp main).rank
  obtain ⟨ν,phase⟩ := reach stop [] full t hc main hs
  have eq : μ = ν.map halted := by
    apply (phase.segment.resume k (Nat.le_of_succ_le fuel)).trans
    rw [PMF.map]
    apply CVPRelease.Flow.bind_on
    intro y hy
    obtain ⟨pc,ready⟩ := (phase.post y hy).1
    obtain ⟨_,_,_,out⟩ := ready
    have here : (compile stop c S [])[y.state.pc]? = some .halt := by rw [pc]; exact fetch c S
    have bound := phase.segment.bounded y hy
    rw [show k-y.ticks = 1+(k-y.ticks-1) by omega,run_add,run_one,step_halt _ _ out.live here,
      PMF.pure_bind]
    exact run_halted _ _ _ rfl
  constructor
  · rw [eq,← phase.law,PMF.map_comp,PMF.map_comp]
    exact Repeat.map_on fun y hy => read_eq (s:=y.state) full pos (phase.post y hy).1.2
  · intro z hz
    rw [eq] at hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨⟨pc,ready⟩,time⟩ := phase.post y hy
    have visible : y.value ∈ (law c S (Rect.cost hs) A).support := by
      rw [← phase.law];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hy,rfl⟩
    change y.state.time ≤ 0 + _ at time
    rw [Nat.zero_add] at time
    obtain ⟨a,mem⟩ := StreamGate.memory full pos ready
    exact ⟨rfl,pc,Nat.add_le_add_right time 1,y.value,visible,read_eq (s:=y.state) full pos ready,a,mem⟩

#print axioms program
#print axioms length
#print axioms read_eq
#print axioms observed
end CVPRelease.StreamPrefix
