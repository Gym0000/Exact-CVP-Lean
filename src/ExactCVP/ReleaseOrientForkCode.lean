import ExactCVP.ReleaseOrientTest
import ExactCVP.ReleaseSparsePairs
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseFlagStage

/-! # Raw orientation caller and its two continuations

All addresses are words. The only program parameter is the future body
which supplies the two chronological dense replies. In particular the
dimensions, lengths, schedule, addresses and branch are all runtime data.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

/-- Logical contents of the raw registers and their read-only regions. -/
structure Request (m n : ℕ) where
  c : Schedule
  B : Basis m n
  t : Fin m → ℚ
  w : Fin n → Bool
  xs : List (Coeff n)
  ys : List (Coeff n)
  x : ℕ
  y : ℕ
  shift : ℕ
  F : ℕ
  matrix : ℕ
  target : ℕ

namespace Request

variable (r : Request m n)

abbrev u := r.xs.length
abbrev v := r.ys.length
def count := r.u * r.v
def cutoff := 2 ^ (n - hot r.c n)
def Small := r.count ≤ r.cutoff
instance : Decidable r.Small := Nat.decLe _ _

def bases : SparsePairs.Bases :=
  ⟨r.x, r.y, r.shift, r.matrix, r.target, r.F, r.F + r.count*n,
    r.F + r.count*n + r.count⟩

def stop := r.F + r.count*n + r.count + n
def ceiling := r.F + r.cutoff*n + r.cutoff + n

theorem scaled : r.Small ↔ r.count * 2 ^ hot r.c n ≤ 2 ^ n :=
  OrientTest.sparse_iff r.c n r.u r.v

theorem room (small : r.Small) : r.stop ≤ r.ceiling :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right n small) r.F) small) n

def choice := CleanList.choose r.B r.t (Orient.pairSums (ActualTags.bitLift r.w) r.xs r.ys)

noncomputable def law (Z : Program) (T : ℕ → ℕ) :=
  Orient.law r.c r.B r.t r.w r.xs r.ys Z T

end Request

/-- Copy only the five raw test words. The zero is initialized here. -/
def testOps : Ops :=
  [.const r[209] 0, .add r[200] r[121] r[209], .add r[201] r[123] r[209],
   .add r[202] r[122] r[209], .add r[203] r[124] r[209], .add r[204] r[125] r[209]]

def front : Text := .seq (block testOps) OrientTest.program

/-- Both arms reconstruct the scalar scorer ABI from the original words. -/
def scoreOps : Ops :=
  [.const r[209] 0, .add r[210] r[120] r[209], .add r[211] r[121] r[209],
   .add r[212] r[130] r[209], .add r[213] r[131] r[209]]

def listOps : Ops :=
  [.add r[200] r[124] r[209], .add r[201] r[125] r[209],
   .add r[203] r[126] r[209], .add r[204] r[127] r[209],
   .add r[205] r[128] r[209], .add r[214] r[129] r[209]]

/-- Allocate consecutive sums, keys and answer. The search preserves 217
and 225, so even a zero-length output requires no epilogue. -/
def allocOps : Ops :=
  [.mul r[215] r[200] r[201], .mul r[216] r[215] r[211],
   .add r[216] r[214] r[216], .add r[206] r[216] r[215],
   .add r[217] r[206] r[209], .add r[225] r[206] r[211]]

def prepare : Text := .seq (block scoreOps) (.seq (block listOps) (block allocOps))
def sparse : Text := .seq prepare SparsePairs.searchText

/-- The dense body returns a descriptor address in 222 and a clean bank
in 225. Reserve its first n words for the double-miss fallback. -/
def reserveOps : Ops :=
  [.add r[223] r[225] r[209], .add r[225] r[225] r[211]]

def finish : Text := .seq (block scoreOps) (.seq (block reserveOps) ScoreFold.pairText)
def denseArm (body : Text) : Text := .seq body finish
def program (body : Text) : Text := .seq front (.ifPos r[210] sparse (denseArm body))
def code (body : Text) (pc : ℕ) : Program := fragment ctl (lowered (program body)) pc

def densePC (pc : ℕ) := pc + 29
def foldPC (body : Text) (pc : ℕ) := densePC pc + (lowered body).size
def sparsePC (body : Text) (pc : ℕ) := foldPC body pc + 128
def exitPC (body : Text) (pc : ℕ) := sparsePC body pc + 146

theorem front_size : (lowered front).size = 28 := rfl
theorem prepare_size : (lowered prepare).size = 17 := rfl
theorem sparse_size : (lowered sparse).size = 146 := rfl
theorem finish_size : (lowered finish).size = 126 := rfl
theorem dense_size (body : Text) : (lowered (denseArm body)).size = (lowered body).size + 126 :=
  rfl

theorem size (body : Text) : (lowered (program body)).size = (lowered body).size + 303 := by
  change 28 + (146 + ((lowered body).size + 126) + 3) = _
  omega

theorem code_length (body : Text) (pc : ℕ) : (code body pc).length = (lowered body).size + 303 := by
  simp only [code, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem exit_eq (body : Text) (pc : ℕ) :
    exitPC body pc = pc + (lowered (program body)).size := by
  rw [size]
  unfold exitPC sparsePC foldPC densePC
  omega

theorem separated (body : Text) (pc : ℕ) : densePC pc < sparsePC body pc := by
  unfold sparsePC foldPC
  omega

theorem fixed_clean : coinFree (lowered front) = true ∧ coinFree (lowered sparse) = true ∧
    coinFree (lowered finish) = true := ⟨rfl, rfl, rfl⟩

theorem embedded (body : Text) {pc : ℕ} {P : Program} (h : At P pc (code body pc)) :
    At P (pc+6) (OrientTest.codeAt (pc+6)) ∧
    At P (densePC pc) (fragment ctl (lowered body) (densePC pc)) ∧
    At P (foldPC body pc+7) (ScoreFold.pairProgram (foldPC body pc+7)) ∧
    At P (sparsePC body pc+17) (SparsePairs.searchProgram (sparsePC body pc+17)) := by
  obtain ⟨_, no, _, yes⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts h.second
  have hp : pc+(lowered front).size+(lowered (denseArm body)).size+3 = sparsePC body pc := by
    rw [front_size, dense_size]
    unfold sparsePC foldPC densePC
    omega
  rw [hp] at yes
  exact ⟨h.first.second, no.first, no.second.second.second, yes.second⟩

#print axioms program
#print axioms code
#print axioms embedded
#print axioms fixed_clean

end CVPRelease.OrientFork

