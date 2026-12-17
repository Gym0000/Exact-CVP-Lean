import ExactCVP.ReleaseSmallPrice

/-! # A single physical program for every exceptional rank, including zero -/
namespace CVPRelease.SmallArm
open LinftySVP.Algorithm (Program State WellFormed)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open FlagLayout (Bases)
open FlagImage (Local)
open Greedy (Tapes replay)
open SmallDispatch (branch branchFee skipFee fallback fall)
open SmallPrice (space cost tailFee)
open SmallCache (Done)

def decision (pc : ℕ) : Program :=
  [.jmpPos 220 (pc+368)] ++ (fall ⟨216,by decide⟩ (pc+364) (pc+541) ++
    SmallFinish.program (pc+368))

def program (pc : ℕ) : Program :=
  [.jmpPos 240 (pc+5)] ++ (fall ⟨246,by decide⟩ (pc+1) (pc+541) ++
    (TinyFront.program (pc+5) ++ decision pc))

theorem length (pc : ℕ) : (program pc).length = 541 := by
  simp only [program,decision,List.length_append,List.length_cons,List.length_nil,
    SmallDispatch.length,TinyFront.program_length,SmallFinish.length]

variable {m n pc L : ℕ} {a : Bases} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
  {s v u : State} {c : Schedule} {S H : Program}

def exitFee (pc n L : ℕ) :=
  branchFee (pc+368) 1 + skipFee (pc+541) (space n L) + tailFee pc n L

theorem decideRow (full : LinearIndependent ℚ A.col) (data : FlagImage.resident c A t x n a s)
    (limit : a.free ≤ Update.ceiling n (cvpBits A t).length)
    (out : Done a A t x s v) (live : v.halted = false) (wf : WellFormed v)
    (start : v.pc = pc+363) (here : Guest.Placed H (pc+363) (decision pc)) :
    let L := (cvpBits A t).length
    ∃ z, Local H v z (exitFee pc n L) ∧ z.pc = pc+541 ∧
      SearchFork.Output L (space n L) (replay A x n).change
        (Reduced.small (replay A x n).basis t) z := by
  intro L
  let A' := (replay A x n).basis
  have hm := (InputBounds.input full t).rows
  unfold decision at here
  have test : H[v.pc]? = some (.jmpPos 220 (pc+368)) := by
    rw [start]; exact Compile.placed_left here 0 (by simp)
  have rest := Compile.placed_right here
  have bit : (Tiny.checked (Tiny.table A')).toNat.size ≤ 1 := by
    cases Tiny.checked (Tiny.table A') <;> decide
  obtain ⟨b,path,mem,atPC⟩ := branch 220 (by decide) out.check.flag bit live test
  have input := SmallCache.finish full data out mem path.live (path.well wf)
  have small : Reduced.small A' t =
      if Tiny.checked (Tiny.table A') then MixedRadix.best A' t (Tiny.table A') else fun _ => 0 := rfl
  change ∃ z, _ ∧ _ ∧ SearchFork.Output L (space n L) (replay A x n).change (Reduced.small A' t) z
  rw [small]
  change b.pc = if 0 < (Tiny.checked (Tiny.table A')).toNat then pc+368 else v.pc+1 at atPC
  cases flag : Tiny.checked (Tiny.table A') with
  | false =>
    simp only [flag,Bool.toNat_false,lt_self_iff_false,ite_false,start] at atPC
    have site : Guest.Placed H b.pc (fall ⟨216,by decide⟩ b.pc (pc+541)) := by
      rw [atPC]; exact Compile.placed_left rest
    have h := input.memory
    have next := out.next
    rw [← mem] at next
    have room := (SmallPrice.room hm limit).2
    obtain ⟨z,act,endPC,res⟩ := fallback (Or.inl rfl) next h.nreg h.wire h.ptr h.coeff
      h.high input.caller (by rw [mem];exact out.clean)
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans room) input.well input.live site
    rw [ite_eq_right (by decide)]
    exact ⟨z,Update.relax (path.join act) (Nat.le_add_right ..),endPC,res⟩
  | true =>
    simp only [flag,Bool.toNat_true,Nat.zero_lt_one,ite_true] at atPC
    have site : Guest.Placed H b.pc (SmallFinish.program b.pc) := by
      rw [atPC]; exact Compile.placed_right rest
    have room := SmallPrice.end_bound hm limit
    obtain ⟨z,act,endPC,res⟩ := SmallFinish.execute input
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans room) site
    rw [atPC] at act endPC
    have run := Update.relax act (SmallPrice.fee pc hm limit)
    rw [ite_eq_left rfl]
    exact ⟨z,Update.relax (path.join run)
      (Nat.add_le_add_right (Nat.le_add_right ..) _),endPC,res⟩

theorem cap (ha : a.free ≤ FlagImage.reached (Update.plan c S).grow n L n) :
    a.free ≤ Update.ceiling n L := by
  let g := (Update.plan c S).grow
  change a.free ≤ FlagImage.top g n L
  exact ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (g n L) (Nat.le_succ n)) _)

theorem execute (full : LinearIndependent ℚ A.col)
    (entry : SearchFork.Input (Update.plan c S) c A t x s)
    (here : Guest.Placed H s.pc (program s.pc)) :
    let L := (cvpBits A t).length
    ∃ z, Local H s z (cost s.pc n L) ∧ z.pc = s.pc+541 ∧
      SearchFork.Output L (space n L) (replay A x n).change
        (Reduced.small (replay A x n).basis t) z := by
  intro L
  obtain ⟨a,data,below⟩ := entry.stored
  have limit := cap below
  have hm := (InputBounds.input full t).rows
  unfold program at here
  have test : H[s.pc]? = some (.jmpPos 240 (s.pc+5)) := Compile.placed_left here 0 (by simp)
  have rest := Compile.placed_right here
  obtain ⟨b,path,mem,atPC⟩ := branch 240 (by decide) data.header.rank
    (Nat.size_le.mpr Nat.lt_two_pow_self) entry.live test
  have bank : FlagImage.resident c A t x n a b := by
    unfold FlagImage.resident; rw [mem]; exact data
  by_cases pos : 0 < n
  · rw [ite_eq_left pos] at atPC
    have blocks := Compile.placed_right rest
    have site : Guest.Placed H b.pc (TinyFront.program b.pc) := by
      rw [atPC]; exact Compile.placed_left blocks
    have tail := Compile.placed_right blocks
    rw [TinyFront.program_length] at tail
    obtain ⟨v,mv,loc,done⟩ := SmallCache.execute full bank limit pos path.live site
    rw [atPC] at loc mv
    obtain ⟨z,go,endPC,result⟩ := decideRow full bank limit done mv.live
      (mv.well (path.well entry.well)) loc tail
    refine ⟨z,Update.relax ((path.join mv).join go) ?_,endPC,result⟩
    unfold cost exitFee L; omega
  · rw [ite_eq_right pos] at atPC
    have site : Guest.Placed H b.pc (fall ⟨246,by decide⟩ b.pc (s.pc+541)) := by
      rw [atPC]; exact Compile.placed_left rest
    have room := (SmallPrice.room hm limit).1
    obtain ⟨z,act,endPC,result⟩ := fallback (Or.inr rfl) bank.header.next bank.header.rank
      bank.header.length bank.header.change bank.coeff bank.layout.changeHigh
      bank.layout.transformation bank.clean ((Nat.size_le.mpr Nat.lt_two_pow_self).trans room)
      (path.well entry.well) path.live site
    have zero : Reduced.small (replay A x n).basis t = fun _ => 0 := by
      funext i; exact False.elim (pos (Nat.zero_lt_of_lt i.isLt))
    rw [zero]
    refine ⟨z,Update.relax (path.join act) ?_,endPC,result⟩
    unfold cost L; omega

#print axioms program
#print axioms decideRow
#print axioms execute
end CVPRelease.SmallArm
