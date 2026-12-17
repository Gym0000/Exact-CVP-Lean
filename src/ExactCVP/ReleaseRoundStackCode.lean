import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseOrientRelease

/-! # The round's live register bank and its two relocatable trial slots -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Program)
open RoundImage (Body Branches)
open TurnStack (pushOps popOps image ticks)
open scoped RSA.Machine.Primitives

/-- All and only the words needed again at the join, in increasing order.
The link is saved separately at the lowest address of the frame. -/
def bank : List Spill.Reg :=
  [r[105], r[115], r[119], r[120], r[121], r[122], r[123], r[124], r[125], r[126], r[127],
   r[131], r[132], r[150], r[151], r[165], r[166], r[167], r[168], r[169], r[170], r[171],
   r[220], r[221], r[222], r[223], r[224], r[226], r[227], r[231], r[239], r[240], r[241],
   r[242], r[243], r[244], r[245]]

theorem valid : TurnStack.Valid bank := TurnStack.legal_valid (by decide)

theorem mem_bank (i : ℕ) :
    i ∈ bank.map Fin.val ↔ RoundImage.fixed i ∨ i = 150 ∨ i = 151 ∨
      i = 169 ∨ i = 170 ∨ i = 171 := by
  have eq : bank.map Fin.val =
      [105,115,119,120,121,122,123,124,125,126,127,131,132,150,151,165,166,167,168,169,170,
       171,220,221,222,223,224,226,227,231,239,240,241,242,243,244,245] := rfl
  rw [eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, RoundImage.fixed]
  omega

theorem bank_length : bank.length = 37 := rfl
theorem frame_end (F : ℕ) : TurnStack.top F bank = F+38 := rfl
theorem steps : ticks bank = 119 := rfl

def push := TurnStack.push bank
def pop := TurnStack.pop bank
def pushCode := image (pushOps bank)
def popCode := image (popOps bank)

theorem push_length : pushCode.length = 119 :=
  (TurnStack.length _).trans ((TurnStack.push_length _).trans steps)

theorem pop_length : popCode.length = 119 :=
  (TurnStack.length _).trans ((TurnStack.pop_length _).trans steps)

/-- The worker sees its true address, including the full cost in instructions of the push. -/
def slot (pc : ℕ) := pc + 119
def popPC (body : Body) (pc : ℕ) := slot pc + (body (slot pc)).length
def wrap (body : Body) (pc : ℕ) : Program := pushCode ++ (body (slot pc) ++ popCode)

def branches (b : Branches) : Branches := ⟨wrap b.direct, wrap b.paired⟩
def program (b : Branches) (pc : ℕ) := RoundImage.program (branches b) pc

def directPC (pc : ℕ) := slot (RoundImage.cold pc)
def pairedPC (b : Branches) (pc : ℕ) := slot (RoundImage.hot (branches b) pc)
def directLength (b : Branches) (pc : ℕ) := (b.direct (directPC pc)).length
def pairedLength (b : Branches) (pc : ℕ) := (b.paired (pairedPC b pc)).length

theorem wrap_length (body : Body) (pc : ℕ) :
    (wrap body pc).length = 238 + (body (slot pc)).length := by
  rw [wrap, List.length_append, List.length_append, push_length, pop_length]
  omega

theorem wrap_end (body : Body) (pc : ℕ) :
    pc + (wrap body pc).length = popPC body pc + 119 := by
  rw [wrap_length, popPC, slot]
  omega

variable {P : Program} {pc : ℕ} {body : Body} {b : Branches}

structure Site (P : Program) (body : Body) (pc : ℕ) : Prop where
  save : Guest.Placed P pc pushCode
  worker : Guest.Placed P (slot pc) (body (slot pc))
  restore : Guest.Placed P (popPC body pc) popCode

theorem split (here : Guest.Placed P pc (wrap body pc)) : Site P body pc := by
  unfold wrap at here
  have h := Compile.placed_right here
  rw [push_length] at h
  exact ⟨Compile.placed_left here, Compile.placed_left h, Compile.placed_right h⟩

theorem sites (here : Guest.Placed P pc (program b pc)) :
    RoundImage.Sites P (branches b) pc ∧ Site P b.direct (RoundImage.cold pc) ∧
      Site P b.paired (RoundImage.hot (branches b) pc) := by
  have loc := RoundImage.sites here
  exact ⟨loc, split loc.direct, split loc.paired⟩

theorem slots (here : Guest.Placed P pc (program b pc)) :
    Guest.Placed P (directPC pc) (b.direct (directPC pc)) ∧
    Guest.Placed P (pairedPC b pc) (b.paired (pairedPC b pc)) :=
  ⟨(sites here).2.1.worker, (sites here).2.2.worker⟩

theorem installed (before after : Program) (b : Branches) :
    Guest.Placed (before ++ program b before.length ++ after) before.length
      (program b before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem direct_eq (pc : ℕ) : directPC pc = pc+155 := rfl

theorem jump_eq (b : Branches) (pc : ℕ) :
    RoundImage.jump (branches b) pc = pc+274+directLength b pc := by
  change RoundImage.cold pc + (wrap b.direct (RoundImage.cold pc)).length = _
  rw [wrap_length]
  change pc+36 + (238+directLength b pc) = _
  omega

theorem hot_eq (b : Branches) (pc : ℕ) :
    RoundImage.hot (branches b) pc = pc+275+directLength b pc := by
  rw [RoundImage.hot, jump_eq]
  omega

theorem paired_eq (b : Branches) (pc : ℕ) :
    pairedPC b pc = pc+394+directLength b pc := by
  rw [pairedPC, slot, hot_eq]
  omega

theorem score_eq (b : Branches) (pc : ℕ) :
    RoundImage.score (branches b) pc = pc+513+directLength b pc+pairedLength b pc := by
  let a := RoundImage.hot (branches b) pc
  change a + (wrap b.paired a).length = _
  rw [wrap_length]
  change RoundImage.hot (branches b) pc + (238+pairedLength b pc) = _
  rw [hot_eq]
  omega

theorem length (b : Branches) (pc : ℕ) :
    (program b pc).length = 579 + directLength b pc + pairedLength b pc := by
  rw [program, RoundImage.length]
  change 103 + (wrap b.direct _).length + (wrap b.paired _).length = _
  rw [wrap_length, wrap_length]
  change 103 + (238 + directLength b pc) + (238 + pairedLength b pc) = _
  omega

theorem done_eq (b : Branches) (pc : ℕ) :
    RoundImage.donePC (branches b) pc = pc+579+directLength b pc+pairedLength b pc := by
  rw [RoundImage.done_eq, ← program, length]
  omega

#print axioms bank
#print axioms valid
#print axioms mem_bank
#print axioms push
#print axioms pop
#print axioms pushCode
#print axioms popCode
#print axioms wrap
#print axioms branches
#print axioms program
#print axioms slots
#print axioms installed
#print axioms length
#print axioms score_eq
#print axioms done_eq

end CVPRelease.RoundStack
