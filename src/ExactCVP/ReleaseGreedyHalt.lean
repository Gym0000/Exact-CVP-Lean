import ExactCVP.ReleaseGreedyMachine

/-!
# A native all-input, all-rank preprocessing theorem at the final boundary

The output distribution below is a function of the halted CPU memory.
The proof history is not an additional input and is not read by the machine.
-/
namespace CVPRelease.GreedyMachine
open LinftySVP.Algorithm (Program State init execute run loadBits WellFormed
  run_one run_add step_halt run_halted)
open CVPRelease.Flow
open CVP.Parameters (Schedule Cost HasRate)
open FlagImage (Stage Sites)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open CVPBase (LLLState)
open GDD.Prob (eventProb)

variable {c : Schedule} {S H : Program} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {ρ : ℝ} {U : Cost}

/-- One physical exit for each supported prefix, including calls in which
every decoded candidate was absent or unusable. -/
def Handed (c : Schedule) (S : Program) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (s : State) : Prop :=
  s.pc = GreedyGate.next S ∧ s.halted = false ∧ WellFormed s ∧
  read m n s.mem = replay A x n ∧
  ∃ a, FlagImage.resident c A t x n a s ∧
    a.free ≤ FlagImage.reached (Update.plan c S).grow n (cvpBits A t).length n

theorem prefix_run (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ) (rest : Program) :
    let H := ColumnRAM.fixed c ++ (core S ++ rest)
    let L := (cvpBits A t).length
    ∃ μ, Stage H (init (loadBits (cvpBits A t))) (fee c S (Rect.cost hs) n L)
      (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n) (Handed c S A t) μ := by
  intro H L
  obtain ⟨v,z,h,_,_,first,pc,alive,here,ticks,time,well,_⟩ :=
    ColumnRAM.fixed_run (core S ++ rest) A t schedule
  rw [pc] at here
  have initial : ColumnGate.Ready c A t z := ⟨pc,alive,well,v.mem,h.result⟩
  let r : SearchFork.Arms := ⟨fun _ => [.halt],fun _ _ _ _ => [.halt]⟩
  have loc : Sites (GreedyGate.parts r) H S := sites _ here.left
  obtain ⟨ν,result⟩ := FlagImage.history loc
    (GreedyGate.tasks (r:=r) (S:=S) (c:=c) A t full) hs full initial n le_rfl
  have prefixRun : FlagImage.Local H (init (loadBits (cvpBits A t))) z
      (64*L+153+ColumnRAM.budget c L) :=
    ⟨⟨_,ticks.trans (Nat.le_add_right ..),first⟩,
      time.trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..)),alive⟩
  obtain ⟨μ,done⟩ := result.before prefixRun
  refine ⟨μ,done.segment,done.law,?_⟩
  intro y hy
  obtain ⟨ready,dt⟩ := done.post y hy
  have endAt : y.state.pc = GreedyGate.next S := by
    rw [ready.pc,FlagImage.site,ite_eq_right (Nat.lt_irrefl _),GreedyGate.exit]
  obtain ⟨a,data,limit⟩ := ready.stored
  exact ⟨⟨endAt,ready.live,ready.well,contents full data,a,data,limit⟩,dt⟩

def halted (x : Exit (Tapes n)) := x.state.advance 1 x.state.pc x.state.mem true

theorem stop_at (c : Schedule) (S : Program) :
    (program c S)[GreedyGate.next S]? = some .halt := by
  rw [program,← List.append_assoc,← common,List.getElem?_append_right (common_length c S).le,
    common_length,Nat.sub_self]
  rfl

theorem exact (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ)
    {k : ℕ} (enough : fee c S (Rect.cost hs) n (cvpBits A t).length+1 ≤ k) :
    let ν := execute (program c S) (cvpBits A t) k
    (ν.map (fun z => read m n z.mem)) = Greedy.law A (Driver.rounds n) S (Rect.cost hs) ∧
    ∀ z ∈ ν.support, z.halted = true ∧ z.pc = GreedyGate.next S ∧
      z.time ≤ fee c S (Rect.cost hs) n (cvpBits A t).length + 1 ∧
      ∃ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
        read m n z.mem = replay A x n ∧
        ∃ a, FlagImage.resident c A t x n a z ∧
          a.free ≤ FlagImage.reached (Update.plan c S).grow n (cvpBits A t).length n := by
  intro ν
  obtain ⟨μ,phase⟩ := prefix_run full t schedule hs [.halt]
  have law : ν = μ.map halted := by
    apply (phase.segment.resume k (Nat.le_of_succ_le enough)).trans
    rw [PMF.map]
    apply Flow.bind_on
    intro y hy
    have h := (phase.post y hy).1
    have stop : (ColumnRAM.fixed c ++ (core S ++ [.halt]))[y.state.pc]? = some .halt := by
      rw [h.1]; exact stop_at c S
    have bound := phase.segment.bounded y hy
    rw [show k-y.ticks = 1+(k-y.ticks-1) by omega,run_add,run_one,step_halt _ _ h.2.1 stop,
      PMF.pure_bind]
    exact run_halted _ _ _ rfl
  constructor
  · rw [law,Greedy.law_eq_map,← phase.law,PMF.map_comp,PMF.map_comp]
    exact Repeat.map_on (fun y hy => (phase.post y hy).1.2.2.2.1)
  · intro z hz
    rw [law] at hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨⟨pc,_,_,readback,a,data,loc⟩,spent⟩ := phase.post y hy
    rw [← phase.law]
    change y.state.time ≤ 0 + _ at spent
    rw [Nat.zero_add] at spent
    exact ⟨rfl,pc,Nat.add_le_add_right spent 1,y.value,
      (PMF.mem_support_map_iff ..).mpr ⟨_,hy,rfl⟩,readback,a,data,loc⟩

#print axioms prefix_run
#print axioms exact
end CVPRelease.GreedyMachine
