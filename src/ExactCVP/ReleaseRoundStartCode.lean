import ExactCVP.ReleaseColdCache
import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialAggregate
import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseTransfers

/-! # Fixed text between the descriptor table and the first trial -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open RSA.Machine.Primitives

/-- The order in each link is destination followed by source. -/
def links : List Transfers.Link :=
  [(r[165], r[241]), (r[166], r[240]), (r[167], r[221]), (r[168], r[222])]

def text : Text :=
  .seq ColdCache.text (.seq (block TurnStack.init) (block (Transfers.ops links)))

def program (pc : ℕ) : Program := GramRAM.code text pc

def ticks (m n : ℕ) := ColdCache.ticks m n + (3 + 5)

def writes (f m n : ℕ) : Finset ℕ :=
  ColdCache.writes f m n ∪ ({20, 21, 257} ∪ Transfers.touched links)

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 247 := rfl
theorem length (pc : ℕ) : (program pc).length = 247 := GramRAM.code_length .. |>.trans size

theorem image (pc : ℕ) :
    program pc = ColdCache.program pc ++
      (TurnStack.code (block TurnStack.init) (pc+239) ++ Transfers.program links (pc+242)) := by
  change LinftySVP.Algorithm.Structured.fragment ctl
    (.seq (lowered ColdCache.text) (.seq (lowered (block TurnStack.init))
      (lowered (block (Transfers.ops links))))) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq]
  rfl

theorem sites {P : Program} {pc : ℕ} (here : At P pc (program pc)) :
    At P pc (ColdCache.program pc) ∧
    At P (pc+239) (TurnStack.code (block TurnStack.init) (pc+239)) ∧
    At P (pc+242) (Transfers.program links (pc+242)) :=
  ⟨here.first,here.second.first,here.second.second⟩

theorem touched : Transfers.touched links = {20,165,166,167,168} := by decide

theorem valid : Transfers.valid links := by
  simp [Transfers.valid,links,Transfers.dest,Transfers.src]

variable {s v : Memory} {m n p q f : ℕ}

theorem loaded (h : Transfers.loaded links s v) :
    v 165 = s 241 ∧ v 166 = s 240 ∧ v 167 = s 221 ∧ v 168 = s 222 := by
  simp [Transfers.loaded,links,Transfers.read,Transfers.dest,Transfers.src] at h
  exact h

def copyWidth (m n f : ℕ) := m+n+f.size

theorem bounded (rows : s 241 = (m:ℤ)) (rank : s 240 = (n:ℤ))
    (mat : s 221 = (p:ℤ)) (vec : s 222 = (q:ℤ)) (hp : p ≤ f) (hq : q ≤ f) :
    Transfers.bounded links (copyWidth m n f) s := by
  have := Nat.size_le_size hp
  have := Nat.size_le_size hq
  have := Setup.size_self m
  have := Setup.size_self n
  simp [Transfers.bounded,links,Transfers.read,Transfers.src,rows,rank,mat,vec,
    LinftySVP.Algorithm.addressBits,FasterSVP.RAM.bitsN,copyWidth]
  omega

#print axioms links
#print axioms text
#print axioms program
#print axioms sites
#print axioms bounded
end CVPRelease.RoundStart
