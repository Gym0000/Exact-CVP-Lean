import ExactCVP.ReleaseTrialFold
import ExactCVP.ReleaseNextTurn
import ExactCVP.ReleaseTurnWinner
import ExactCVP.ReleaseTrialTable

/-! # Two paid trial bodies, a single score update and a single handback -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State Memory)
open NextTurn (Exits)
open Spec (Basis Coeff)

abbrev Body := ℕ → Program
structure Branches where
  direct : Body
  paired : Body

def head (pc : ℕ) := pc+3
def cold (pc : ℕ) := head pc+33
def jump (b : Branches) (pc : ℕ) := cold pc + (b.direct (cold pc)).length
def hot (b : Branches) (pc : ℕ) := jump b pc+1
def score (b : Branches) (pc : ℕ) := hot b pc + (b.paired (hot b pc)).length
def back (b : Branches) (pc : ℕ) := score b pc+63
def send (b : Branches) (pc : ℕ) := back b pc+1
def donePC (b : Branches) (pc : ℕ) := send b pc+2

def exits (b : Branches) (pc : ℕ) : Exits :=
  ⟨send b pc,cold pc,hot b pc,score b pc⟩

def program (b : Branches) (pc : ℕ) : Program :=
  TurnWinner.initCode pc ++
    (NextTurn.code (head pc) (exits b pc) ++
    (b.direct (cold pc) ++ ([.jmpPos 225 (score b pc)] ++
    (b.paired (hot b pc) ++ (TurnWinner.code (score b pc) ++
    ([.jmpPos 212 (head pc)] ++ TurnWinner.finishCode (send b pc)))))))

theorem length (b : Branches) (pc : ℕ) :
    (program b pc).length = 103 + (b.direct (cold pc)).length + (b.paired (hot b pc)).length := by
  simp only [program,List.length_append,TurnWinner.init_length,NextTurn.code_length,
    TurnWinner.code_length,List.length_singleton,TurnWinner.finish_length]
  omega

theorem done_eq (b : Branches) (pc : ℕ) : donePC b pc = pc+(program b pc).length := by
  rw [length]
  unfold donePC send back score
  have one : hot b pc = pc+37+(b.direct (cold pc)).length := by
    rw [hot,jump];unfold cold head;omega
  omega

structure Sites (P : Program) (b : Branches) (pc : ℕ) : Prop where
  init : Guest.Placed P pc (TurnWinner.initCode pc)
  header : Guest.Placed P (head pc) (NextTurn.code (head pc) (exits b pc))
  direct : Guest.Placed P (cold pc) (b.direct (cold pc))
  join : P[jump b pc]? = some (.jmpPos 225 (score b pc))
  paired : Guest.Placed P (hot b pc) (b.paired (hot b pc))
  update : Guest.Placed P (score b pc) (TurnWinner.code (score b pc))
  again : P[back b pc]? = some (.jmpPos 212 (head pc))
  finish : Guest.Placed P (send b pc) (TurnWinner.finishCode (send b pc))

variable {P : Program} {b : Branches} {pc : ℕ}

theorem sites (h : Guest.Placed P pc (program b pc)) : Sites P b pc := by
  unfold program at h
  have q := Compile.placed_right h
  rw [TurnWinner.init_length] at q
  have r := Compile.placed_right q
  rw [NextTurn.code_length] at r
  have a := Compile.placed_right r
  have t := Compile.placed_right a
  rw [List.length_singleton] at t
  have c := Compile.placed_right t
  have k := Compile.placed_right c
  rw [TurnWinner.code_length] at k
  have last := Compile.placed_right k
  rw [List.length_singleton] at last
  exact ⟨Compile.placed_left h,Compile.placed_left q,Compile.placed_left r,
    Compile.placed_left a 0 (by simp),Compile.placed_left t,Compile.placed_left c,
    Compile.placed_left k 0 (by simp),last⟩

/-- Only words used again after the scorer are persistent. The caller
initializes its own trial-specific scratch at each entry. -/
def fixed (i : ℕ) : Prop := i = 105 ∨ i = 115 ∨ (119 ≤ i ∧ i ≤ 127) ∨
  i = 131 ∨ i = 132 ∨ (165 ≤ i ∧ i ≤ 168) ∨ (220 ≤ i ∧ i ≤ 224) ∨
  i = 226 ∨ i = 227 ∨ i = 231 ∨ (239 ≤ i ∧ i ≤ 245)

/-- The seven lower guest-header words are deliberately not protected. -/
structure Old (F : ℕ) (v u : Memory) : Prop where
  regs : ∀ i, fixed i → u i = v i
  high : ∀ i, 265 ≤ i → i < F → u i = v i
  link : u 257 = v 257

theorem Old.trans {F G : ℕ} {u v z : Memory} (h : Old F u v) (k : Old G v z) (le : F ≤ G) :
    Old F u z :=
  ⟨fun i hi => (k.regs i hi).trans (h.regs i hi),
    fun i hi lt => (k.high _ hi (lt.trans_le le)).trans (h.high i hi lt),
    k.link.trans h.link⟩

#print axioms program
#print axioms length
#print axioms sites
end CVPRelease.RoundImage
