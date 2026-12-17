import ExactCVP.ReleaseRoundStartOrigin

/-! # Table residency with a moving allocation frontier

The constructor of `TurnTable.Result` fixes register 212 at the word
immediately following the table. The new first free address is strictly
larger. We expose the exact old interface through a one-word projection
and the cursor-independent `NextTurn.Table` directly on the machine.
All physical decoding and all trial laws below use the unmodified RAM.
-/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open TrialTable (Arrays Rows total coldPairs hotPairs copies)
open GridSwitch (upperBase next)
open TurnTable (requests encode read)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {X : ℕ} {u v : Memory}

def script (B : Basis m n) (c : Schedule) (X : ℕ) :=
  requests X (coldPairs B c).length (upperBase B c X) (hotPairs B c).length (copies c n)

structure Resident (B : Basis m n) (c : Schedule) (us : List (Coeff n)) (X : ℕ)
    (v : Memory) : Prop where
  arrays : Arrays B c X v
  rows : Rows B c us X v
  table : NextTurn.Table v X (coldPairs B c) (upperBase B c X) (hotPairs B c)
    (copies c n) (next B c X) (script B c X)
  endAt : v 226 = ((next B c X + 3 * total B c : ℕ):ℤ)

theorem Output.retained (out : Output p q f B t u v)
    (image : TrialTable.Image B c X u) (rows : Rows B c us X u) :
    Resident B c us X v := by
  have endAt : f = next B c X + 3 * total B c :=
    Int.natCast_inj.mp (out.before.symm.trans image.out.next)
  have le : next B c X ≤ f := endAt ▸ Nat.le_add_right ..
  have arr := out.toFrame.arrays image.arrays le
  have lo := arr.high
  have hi := arr.frontier
  have right : X ≤ upperBase B c X := Nat.le_add_right ..
  have len : (script B c X).length = total B c := TurnTable.requests_length ..
  obtain ⟨base,num⟩ := out.toFrame.descriptors
  refine ⟨arr,out.toFrame.rows rows ((GridSwitch.nextBound ..).1.trans le),
    ⟨arr.args,NextTurn.rows_of_pack arr.coldWords (by omega) (NextTurn.accepted_positive B (CVP.Parameters.cold c n)),
      NextTurn.rows_of_pack arr.hotWords (by omega) (NextTurn.accepted_positive B (CVP.Parameters.hot c n)),
      by omega,base.trans image.out.base,by rw [len]; exact num.trans image.out.length,?_,
      fun _ h => NextTurn.origin h⟩,out.cols.trans (congrArg Nat.cast endAt)⟩
  intro i
  have idx := i.isLt.trans_eq (TurnTable.encode_length _)
  rw [len] at idx
  exact (out.high _ (by omega) (by omega)).trans (image.out.table i)

/-- A proof projection, with no execution step. The table end is read
from the actual start of the column allocation. -/
noncomputable def tableView (v : Memory) : Memory := v.update 212 (v 226)

theorem view_eq (v : Memory) (i : ℕ) (ne : i ≠ 212) : tableView v i = v i := by
  simp [tableView,Finsupp.update_apply,ne]

namespace Resident
variable (r : Resident B c us X v)
include r

theorem length : v 151 = (total B c:ℤ) := by
  rw [r.table.length,script,TurnTable.requests_length]
  rfl

theorem read_eq : read v = script B c X := r.table.read_eq

theorem header : v 226 = v 150 + 3 * v 151 := by
  rw [r.endAt,r.table.base,r.length]
  simp

/-- The exact result type, including its cursor equation, for the new
memory viewed at the end of its table. -/
theorem result : TurnTable.Result X (coldPairs B c).length (upperBase B c X)
    (hotPairs B c).length (copies c n) (next B c X) (tableView v) := by
  have a := r.arrays.args
  refine ⟨?_,(view_eq v _ (by decide)).trans r.table.base,
    (view_eq v _ (by decide)).trans r.length,?_,?_⟩
  · cases a
    constructor <;> apply Eq.trans (view_eq v _ (by decide)) <;> assumption
  · simp only [tableView,Finsupp.update_apply, ↓reduceIte]
    exact r.endAt
  · intro i
    have := r.arrays.frontier
    exact (view_eq _ _ (by omega)).trans (r.table.data i)

theorem projected : TrialTable.Image B c X (tableView v) ∧
    Rows B c us X (tableView v) ∧ read (tableView v) = read v := by
  have fr : Frame (next B c X) v (tableView v) := by
    refine ⟨fun i hi _ => view_eq _ _ ?_,fun i hi _ => view_eq _ _ (by omega)⟩
    unfold ColdCache.held at hi
    omega
  exact ⟨⟨fr.arrays r.arrays le_rfl,r.result⟩,fr.rows r.rows (GridSwitch.nextBound ..).1,
    r.result.read_eq.trans r.read_eq.symm⟩

/-- This excludes every choice of parameters in the original predicate.
Its base and length are also determined by physical words 150 and 151. -/
theorem incompatible (M N : ℕ) (ptr : v 212 = (ColdCache.finish (v 226).toNat M N:ℤ))
    (x a y b k d : ℕ) : ¬ TurnTable.Result x a y b k d v := by
  intro other
  have eq : v 212 = v 226 := by
    rw [r.header,other.base,other.length,other.next]
    simp
  rw [ptr,r.endAt,Int.toNat_natCast,ColdCache.finish_eq,Int.natCast_inj] at eq
  omega

/-- Generic observations on the live memory, with multiplicity preserved. -/
theorem decode {α : Type*} (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α) :
    TurnTable.decode v D H z = (coldPairs B c).map D ++ z :: (coldPairs B c).flatMap fun i =>
      (hotPairs B c).flatMap fun j => List.replicate (copies c n) (H i j) := by
  rw [TurnTable.decode,r.read_eq,script,requests]
  have cold := TurnTable.pair_list r.arrays.coldWords
  have hot := TurnTable.pair_list r.arrays.hotWords
  conv_rhs => rw [← cold,← hot]
  simp only [List.map_append,List.map_cons,List.map_flatMap,List.map_replicate,
    List.map_map,List.flatMap_map,Function.comp_def]
  rfl

theorem actual (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    TrialTable.actions B t v search = Positions.actual B t v search := by
  obtain ⟨xs,ys,k⟩ := r.arrays.values
  rw [TrialTable.actions,TurnTable.actions,r.decode,Positions.actual,xs,ys,k,FirstFold.pairPruned]
  simp only [List.map_map,List.flatMap_map,FirstFold.blockActs]

theorem turns (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    TrialTable.actions B t v search = GridOrder.turns B t c us search := by
  have ctr := r.rows.registers.1.counters
  have eq := r.rows.samples.turns_eq t search ctr
  rw [GridArgs.turns,GridArgs.coldScales,GridArgs.hotScales,ctr.lower,ctr.upper,
    Int.toNat_natCast,Int.toNat_natCast] at eq
  rw [r.actual,Positions.actual,r.arrays.values.1,r.arrays.values.2.1,
    show (coldPairs B c).map GridSolve.decode = _ from TurnTable.accepted_eq B _,
    show (hotPairs B c).map GridSolve.decode = _ from TurnTable.accepted_eq B _]
  exact eq

theorem walk (t : Fin m → ℚ) (Z : Program) (T : ℕ → ℕ) :
    TrialTable.walk B t v c Z T = StreamGate.walk B t c Z T us := by
  rw [TrialTable.walk,r.turns]
  rfl

end Resident

#print axioms Output.retained
#print axioms Resident.result
#print axioms Resident.projected
#print axioms Resident.incompatible
#print axioms Resident.turns
#print axioms Resident.walk
end CVPRelease.RoundStart
