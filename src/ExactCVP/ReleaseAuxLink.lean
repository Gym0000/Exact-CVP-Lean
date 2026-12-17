import ExactCVP.ReleaseAuxTurn
import ExactCVP.ReleaseRiseSpace

/-! # Linking a single copy of the physical projection kernel into the reversal

All stochastic and layout obligations are proved here. The two numerical
inequalities charge an invocation at its actual site and bound the new
allocation. The relocation lemma is a static identity of instruction lists.
-/
namespace CVPRelease.AuxRequest
open LinftySVP.Algorithm (Program State Memory)
open RiseLoop (Request Input Start free base)
open GramCore (Data Column)
open FlagImage (Stage)
open SpineLaw (Table Rows erase rank)
open CVPRelease.Flow (Exit)
open RecPlan (fair)

variable {m n i unit grow : ℕ} {x : Input m n} {P : Program} {entry s v z : State}
    {xs : Table} {hi : i+1 < x.frames.length}
    {X : Data m n} {y : Column m}

def program (pc : ℕ) := RiseLoop.program body pc

theorem program_length (pc : ℕ) : (program pc).length = 5152 := by
  rw [program,RiseLoop.program_length,length]

abbrev Positioned := ∀ pc, AuxSeal.program pc = (AuxSeal.program 0).map (GaussRAM.relocate pc)

theorem install (move : Positioned) (pc : ℕ) :
    RiseLoop.installed body pc = AuxSeal.wrapped (RiseLoop.slot pc) := by
  have eq : RiseLoop.relocate (RiseLoop.slot pc) = GaussRAM.relocate (RiseLoop.slot pc) := by
    funext op
    cases op <;> rfl
  rw [RiseLoop.installed,eq]
  exact (RiseFrame.program_relocate _ move _).symm

def Budget (orig : Original x X y entry) (P : Program) (unit grow : ℕ) : Prop :=
  ∀ i (h : i+1 < x.frames.length) xs s (req : Request x P entry unit i h xs s)
    (high : 265 ≤ base s.mem), free s.mem ≤ x.firstFree+n*grow →
    let ok := (facts orig req high).1
    AuxSeal.charge ok (free s.mem) P.length s ≤ unit ∧
      AuxSeal.last ok ≤ free s.mem + grow

theorem single (move : Positioned) (orig : Original x X y entry) (cost : Budget orig P unit grow) :
    RiseSpace.Single x P body entry unit grow := by
  intro i h xs s req high limit site
  have put : Guest.Placed P s.pc (AuxSeal.wrapped s.pc) := by
    rw [req.location,← install move]
    exact site
  obtain ⟨μ,run⟩ := execute orig req high put
  obtain ⟨fee,cap⟩ := cost i h xs s req high limit
  refine ⟨μ,run.segment.weaken fee,run.law,?_⟩
  intro e he
  obtain ⟨⟨ret,above,room⟩,paid⟩ := run.post e he
  exact ⟨⟨ret,above,room.trans cap⟩,paid.trans (Nat.add_le_add_left fee _)⟩

structure Result (x : Input m n) (entry : State) (unit grow : ℕ)
    (ys : Rows (rank x.A x.variance)) (z : State) : Prop where
  output : RiseLoop.Output x body entry unit (erase ys) z
  read : RiseLoop.readRows (rank x.A x.variance) z.mem = ys
  high : 265 ≤ base z.mem
  last : free z.mem ≤ x.firstFree+n*grow

theorem run (move : Positioned) (orig : Original x X y entry) (cost : Budget orig P unit grow)
    (site : Guest.Placed P entry.pc (program entry.pc)) :
    let fee := RiseLoop.cost x body unit entry.pc
    let ans := RecPlan.build fair n (6+Regime.logarithm n) x.A x.t x.variance
    ∃ μ, Stage P entry fee ans (Result x entry unit grow) μ ∧
      μ.map (fun e => RiseLoop.readRows (rank x.A x.variance) e.state.mem) = ans := by
  intro fee ans
  obtain ⟨μ,total,room⟩ := RiseSpace.execute orig.start orig.layout.front site (single move orig cost)
  have h := total.typed
  refine ⟨_,⟨h.segment,h.law,?_⟩,?_⟩
  · intro e he
    obtain ⟨⟨out,read⟩,paid⟩ := h.post e he
    refine ⟨⟨out,read,?_,?_⟩,paid⟩
    all_goals
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
      have size := room v hv
    · exact size.1
    · have count : x.frames.length-1 ≤ n := by have := x.length;omega
      exact size.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  · exact Eq.trans (CVPRelease.Repeat.map_on fun e he => (h.post e he).1.2) h.law

#print axioms program
#print axioms program_length
#print axioms install
#print axioms single
#print axioms run
end CVPRelease.AuxRequest
