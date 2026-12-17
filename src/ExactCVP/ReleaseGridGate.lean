import ExactCVP.ReleaseMainParts

/-!
# Entry to the main search on the actual integer flag

Only the rank guard is used to show a positive column count. In
particular the code is charged and its table interpreted even if
a projected guest produced only invalid replies.
-/
namespace CVPRelease.GridGate
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open FlagLayout (Bases)
open Greedy (Tapes replay)
open GramRebase (current stageWidth)
open LinftySVP.Algorithm (Program State Memory)
open MainParts (Code Price Predicate Verified large beginAt)
open LargeGate (Main link)

def code : Code := fun _ => BasisGrid.program
def price : Price := fun _ => MainPrice.grid

structure Ready (c : Schedule) {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (a : Bases) (s : State) : Prop where
  layout : FlagLayout.Layout (cvpBits A t).length m n a
  limit : a.free ≤ Update.ceiling n (cvpBits A t).length
  grid : ∃ v, BasisGrid.Result c (cvpBits A t).length a (current A t x n) (GramScale.rhs A t)
    (Twice.inputDen A t) (replay A x n).basis (stageWidth (cvpBits A t).length) v s.mem
  original : BasisGrid.Payload A t a (current A t x n) (replay A x n).change s.mem
  cap : (s.mem 239).toNat ≤ MainPrice.space n (cvpBits A t).length
  clean : Guest.Clean (s.mem 239).toNat s.mem
  read : BasisGrid.readBasis s.mem m n = (replay A x n).basis
  list : BasisGrid.readGrid s.mem = GridSolve.widths (replay A x n).basis

def result : Predicate := fun c A t x s => ∃ a, Ready c A t x a s

theorem verified : Verified code MainParts.initial result price := by
  refine ⟨fun _ pc => MainPrice.grid_rate pc,?_⟩
  intro m n H c A t x s main full input live _ pl
  let L := (cvpBits A t).length
  obtain ⟨a,data,ha⟩ := input
  have hm := (InputBounds.input full t).rows
  have dim := (Regime.runs_iff.mp main).rank
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  obtain ⟨z,k,exec,old,_,read,list,free⟩ := BasisGrid.greedy x data full rfl
    (by omega) (GramRebase.stage_small t x full n) den live pl
  have mem : z ∈ (LinftySVP.Algorithm.run H k s).support := by rw [exec.law]; simp
  have spent := exec.polynomial.trans (Nat.add_le_add_left (MainPrice.grid_le hm ha) _)
  have count : k ≤ MainPrice.grid s.pc n L := Nat.le_of_add_le_add_left
    ((PublicCopy.live_ticks mem exec.live).trans spent)
  have cap : (z.mem 239).toNat ≤ MainPrice.space n L := by
    rw [exec.result.profile.next,Int.toNat_natCast]
    exact MainPrice.room hm ha (BasisGrid.entry_bound exec.start.rep exec.start.small exec.start.denBits)
  exact ⟨z,⟨⟨k,count,exec.law⟩,spent,exec.live⟩,by rw [code,BasisGrid.length,exec.pc],
    a,data.layout,ha,⟨s.mem,exec.result⟩,old,cap,free,read,list⟩

def compile (tail : Main) := link (large code tail)

theorem next (c : Schedule) (S : Program) :
    beginAt code c S = 2493 + 16*S.length := by
  rw [beginAt,code,BasisGrid.length,LargeGate.entry]; omega

theorem length (tail : Main) (c : Schedule) (S Z : Program) :
    (compile tail c S Z).length = 2493 + 16*S.length +
      (tail c S Z (2493+16*S.length)).length + 174 := by
  rw [compile,LargeGate.length,MainParts.end_eq,MainParts.endAt,next]

theorem quantitative {tail : Main} (h : MainParts.Pending code result tail) :
    Public.QuantitativeReduction (compile tail) :=
  MainParts.quantitative verified h

theorem reduction {tail : Main} (h : MainParts.Pending code result tail) :
    Spec.Reduction (compile tail) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms code
#print axioms compile
#print axioms verified
#print axioms length
#print axioms quantitative
#print axioms reduction
end CVPRelease.GridGate
