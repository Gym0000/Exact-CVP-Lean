import ExactCVP.ReleaseTurnTable
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseSmallDispatch

/-! # A four-exit dispatcher for resident grid requests

The first test bypasses all loads on exhaustion. The nonempty path consumes
exactly three words, then tests the tag and its predecessor. The caller
chooses all four continuations independently of the placement.
-/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)

structure Exits where
  donePC : ℕ
  directPC : ℕ
  hotPC : ℕ
  pickedPC : ℕ

def stopOps : Ops := [.const r[20] 1]

def fetchOps : Ops :=
  [.const r[20] 1,
   .load r[21] r[150], .add r[150] r[150] r[20],
   .load r[22] r[150], .add r[150] r[150] r[20],
   .load r[23] r[150], .add r[150] r[150] r[20],
   .sub r[151] r[151] r[20], .sub r[24] r[21] r[20]]

def pickOps : Ops :=
  [.mul r[217] r[212] r[20], .add r[225] r[212] r[240], .mul r[212] r[225] r[20]]

def directOps : Ops :=
  [.load r[152] r[22], .add r[22] r[22] r[20], .load r[153] r[22],
   .const r[154] 0, .const r[155] 1]

def hotOps : Ops :=
  [.load r[152] r[23], .add r[23] r[23] r[20], .load r[153] r[23],
   .load r[156] r[22], .add r[22] r[22] r[20], .load r[157] r[22],
   .mul r[154] r[122] r[156], .mul r[155] r[157] r[20]]

def image (os : Ops) (pc : ℕ) : Program := fragment ctl (lowered (block os)) pc

/-- Only internal targets depend on the entry address. Every external
jump is taken using the unit written by the executed path. -/
def code (pc : ℕ) (e : Exits) : Program :=
  [.jmpPos 151 (pc+3)] ++ (image stopOps (pc+1) ++
  ([.jmpPos 20 e.donePC] ++ (image fetchOps (pc+3) ++
  ([.jmpPos 21 (pc+17)] ++ (image pickOps (pc+13) ++
  ([.jmpPos 20 e.pickedPC, .jmpPos 24 (pc+24)] ++ (image directOps (pc+18) ++
  ([.jmpPos 20 e.directPC] ++ (image hotOps (pc+24) ++ [.jmpPos 20 e.hotPC])))))))))

def program (pc donePC directPC hotPC pickedPC : ℕ) : Program :=
  code pc ⟨donePC, directPC, hotPC, pickedPC⟩

theorem code_length (pc : ℕ) (e : Exits) : (code pc e).length = 33 := rfl
theorem ordinary (pc : ℕ) (e : Exits) : (code pc e).all GridRAM.ordinary = true := rfl

theorem embedded (pre post : Program) (e : Exits) :
    At (pre ++ code pre.length e ++ post) pre.length (code pre.length e) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

structure Layout (P : Program) (pc : ℕ) (e : Exits) : Prop where
  first : P[pc]? = some (.jmpPos 151 (pc+3))
  stop : At P (pc+1) (image stopOps (pc+1))
  done : P[pc+2]? = some (.jmpPos 20 e.donePC)
  fetch : At P (pc+3) (image fetchOps (pc+3))
  tag : P[pc+12]? = some (.jmpPos 21 (pc+17))
  pick : At P (pc+13) (image pickOps (pc+13))
  picked : P[pc+16]? = some (.jmpPos 20 e.pickedPC)
  test : P[pc+17]? = some (.jmpPos 24 (pc+24))
  direct : At P (pc+18) (image directOps (pc+18))
  toDirect : P[pc+23]? = some (.jmpPos 20 e.directPC)
  hot : At P (pc+24) (image hotOps (pc+24))
  toHot : P[pc+32]? = some (.jmpPos 20 e.hotPC)

theorem layout {P : Program} {pc : ℕ} {e : Exits} (h : At P pc (code pc e)) : Layout P pc e := by
  have a := h.right
  have b := a.right.right
  have c := b.right.right
  have d := c.right.right
  have f := d.right.right
  exact ⟨h 0 (by rw [code_length]; decide), a.left, h 2 (by rw [code_length]; decide),
    b.left, h 12 (by rw [code_length]; decide), c.left, h 16 (by rw [code_length]; decide),
    h 17 (by rw [code_length]; decide), d.left, h 23 (by rw [code_length]; decide),
    f.left, h 32 (by rw [code_length]; decide)⟩

/-- Exact sets of destinations, including scratch. -/
def fetchWrites : Finset ℕ := {20,21,22,23,24,150,151}
def pickWrites : Finset ℕ := {217,225,212}
def directWrites : Finset ℕ := {22,152,153,154,155}
def hotWrites : Finset ℕ := {22,23,152,153,154,155,156,157}

def fetchReads (d : ℕ) : Finset ℕ := {20,21,150,151,d,d+1,d+2}
def pickReads : Finset ℕ := {20,212,240,225}
def directReads (x : ℕ) : Finset ℕ := {20,22,x,x+1}
def hotReads (x y : ℕ) : Finset ℕ := {20,22,23,122,156,157,x,x+1,y,y+1}

def fetchLog (d : ℕ) (r : Request) : Log :=
  [none, some (.read d r.kind), none, some (.read (d+1) r.x), none,
   some (.read (d+2) r.y), none, none, none]

def directLog (x : ℕ) (q : Grid.Width) : Log :=
  [some (.read x q.1), none, some (.read (x+1) q.2), none, none]

def hotLog (x y : ℕ) (u q : Grid.Width) : Log :=
  [some (.read y q.1), none, some (.read (y+1) q.2),
   some (.read x u.1), none, some (.read (x+1) u.2), none, none]

#print axioms image
#print axioms code
#print axioms program
#print axioms layout

end CVPRelease.NextTurn
