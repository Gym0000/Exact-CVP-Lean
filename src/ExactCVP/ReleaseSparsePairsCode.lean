import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseScoreRAM

/-!
# The sparse Cartesian search and its calling convention

The product is materialized in increasing flat word order. Each positive iteration
decodes a word index into a row and column, then the row into two source IDs.
The only divisions are inside this loop. The same forward writer implements the
final copy and the empty case, with a different word-producing block in each case.
-/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Split (IntTable)
open Edge (Fits FitsTable)

variable {u v n w : ℕ} {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

/-- Row-major product with the right index varying fastest. -/
def rows (X : IntTable u n) (Y : IntTable v n) (h : Coeff n) : IntTable (u*v) n :=
  fun i => X i.divNat + Y i.modNat + h

/-- Equality of lists, including all repetitions, even at stride zero. -/
theorem rows_order (X : IntTable u n) (Y : IntTable v n) (h : Coeff n) :
    List.ofFn (rows X Y h) = Orient.pairSums h (List.ofFn X) (List.ofFn Y) := by
  have pair : List.ofFn (fun i : Fin (u*v) => (X i.divNat, Y i.modNat)) =
      (List.ofFn X).product (List.ofFn Y) := by
    rw [List.ofFn_mul, List.product, List.flatMap_def, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    let k : Fin (u*v) := ⟨i.val*v+j.val, Edge.flat_bound i j⟩
    have eq : k = finProdFinEquiv (i,j) := by
      apply Fin.ext
      change i.val*v + j.val = j.val + v*i.val
      rw [Nat.mul_comm, Nat.add_comm]
    have inv : (k.divNat,k.modNat) = (i,j) := by
      rw [eq]
      exact finProdFinEquiv.symm_apply_apply (i,j)
    exact congrArg (fun e : Fin u × Fin v => (X e.1,Y e.2)) inv
  rw [Orient.pairSums, ← pair, List.map_ofFn]
  rfl

theorem rows_list (xs ys : List (Coeff n)) (h : Coeff n) :
    List.ofFn (rows xs.get ys.get h) = Orient.pairSums h xs ys := by
  rw [rows_order, List.ofFn_get, List.ofFn_get]

theorem sum_bits {a b c : ℤ} (ha : LinftySVP.Algorithm.bits a ≤ w)
    (hb : LinftySVP.Algorithm.bits b ≤ w) (hc : LinftySVP.Algorithm.bits c ≤ w) :
    LinftySVP.Algorithm.bits (a+b+c) ≤ w+2 :=
  bits_add_bound _ _ (bits_add_bound _ _ ha hb) (hc.trans (Nat.le_succ _))

theorem rows_fit (hx : FitsTable w X) (hy : FitsTable w Y) (hh : Fits w h) :
    FitsTable (w+2) (rows X Y h) :=
  fun i j => sum_bits (hx i.divNat j) (hy i.modNat j) (hh j)

/-- All pointers are runtime arguments. The sum and score buffers have
lengths u*v*n and u*v, and the answer occupies n words. -/
structure Bases where
  x : ℕ
  y : ℕ
  shift : ℕ
  matrix : ℕ
  target : ℕ
  sums : ℕ
  scores : ℕ
  answer : ℕ

open RSA.Machine.Primitives

/-- Register 215 is computed here. It is the count used by ScoreRAM. -/
def startOps : Ops :=
  [.mul ⟨215, by decide⟩ ⟨200, by decide⟩ ⟨201, by decide⟩,
   .mul ⟨41, by decide⟩ ⟨215, by decide⟩ ⟨211, by decide⟩,
   .const ⟨40, by decide⟩ 1,
   .const ⟨52, by decide⟩ 0,
   .mul ⟨53, by decide⟩ ⟨214, by decide⟩ ⟨40, by decide⟩]

def columnOps : Ops :=
  [.ediv ⟨43, by decide⟩ ⟨52, by decide⟩ ⟨211, by decide⟩,
   .mul ⟨44, by decide⟩ ⟨43, by decide⟩ ⟨211, by decide⟩,
   .sub ⟨44, by decide⟩ ⟨52, by decide⟩ ⟨44, by decide⟩]

def indexOps : Ops :=
  [.ediv ⟨45, by decide⟩ ⟨43, by decide⟩ ⟨201, by decide⟩,
   .mul ⟨46, by decide⟩ ⟨45, by decide⟩ ⟨201, by decide⟩,
   .sub ⟨46, by decide⟩ ⟨43, by decide⟩ ⟨46, by decide⟩]

def addressOps : Ops :=
  [.mul ⟨45, by decide⟩ ⟨45, by decide⟩ ⟨211, by decide⟩,
   .add ⟨45, by decide⟩ ⟨203, by decide⟩ ⟨45, by decide⟩,
   .add ⟨45, by decide⟩ ⟨45, by decide⟩ ⟨44, by decide⟩,
   .mul ⟨46, by decide⟩ ⟨46, by decide⟩ ⟨211, by decide⟩,
   .add ⟨46, by decide⟩ ⟨204, by decide⟩ ⟨46, by decide⟩,
   .add ⟨46, by decide⟩ ⟨46, by decide⟩ ⟨44, by decide⟩,
   .add ⟨47, by decide⟩ ⟨205, by decide⟩ ⟨44, by decide⟩]

def sumOps : Ops :=
  [.load ⟨42, by decide⟩ ⟨45, by decide⟩,
   .load ⟨48, by decide⟩ ⟨46, by decide⟩,
   .load ⟨49, by decide⟩ ⟨47, by decide⟩,
   .add ⟨42, by decide⟩ ⟨42, by decide⟩ ⟨48, by decide⟩,
   .add ⟨42, by decide⟩ ⟨42, by decide⟩ ⟨49, by decide⟩]

def sumWord : Text := .seq (.seq (block columnOps) (block indexOps))
  (.seq (block addressOps) (block sumOps))

def putOps : Ops :=
  [.store ⟨53, by decide⟩ ⟨42, by decide⟩,
   .add ⟨53, by decide⟩ ⟨53, by decide⟩ ⟨40, by decide⟩,
   .add ⟨52, by decide⟩ ⟨52, by decide⟩ ⟨40, by decide⟩,
   .sub ⟨41, by decide⟩ ⟨41, by decide⟩ ⟨40, by decide⟩]

def writer (word : Text) : Text := .whilePos ⟨41, by decide⟩ (.seq word (block putOps))

def pairText : Text := .seq (block startOps) (writer sumWord)

/-- Common initialization of the answer cursor in both branches. -/
def answerOps : Ops :=
  [.const ⟨40, by decide⟩ 1,
   .mul ⟨41, by decide⟩ ⟨211, by decide⟩ ⟨40, by decide⟩,
   .const ⟨52, by decide⟩ 0,
   .mul ⟨53, by decide⟩ ⟨206, by decide⟩ ⟨40, by decide⟩]

def sourceOps : Ops :=
  [.mul ⟨50, by decide⟩ ⟨33, by decide⟩ ⟨211, by decide⟩,
   .add ⟨50, by decide⟩ ⟨214, by decide⟩ ⟨50, by decide⟩]

def copyOps : Ops :=
  [.add ⟨42, by decide⟩ ⟨50, by decide⟩ ⟨52, by decide⟩,
   .load ⟨42, by decide⟩ ⟨42, by decide⟩]

/-- Empty cursors coincide with their bases. No coefficient or score is read. -/
def emptyOps : Ops :=
  [.mul ⟨28, by decide⟩ ⟨214, by decide⟩ ⟨40, by decide⟩,
   .mul ⟨31, by decide⟩ ⟨216, by decide⟩ ⟨40, by decide⟩,
   .const ⟨33, by decide⟩ 0,
   .const ⟨220, by decide⟩ 0]

def zeroOps : Ops := [.const ⟨42, by decide⟩ 0]

def copyText : Text := .seq (block sourceOps) (writer (block copyOps))
def emptyText : Text := .seq (block emptyOps) (writer (block zeroOps))
def guardedText : Text := .ifPos ⟨215, by decide⟩ (.seq ScoreRAM.selectText copyText) emptyText
def searchText : Text := .seq pairText (.seq (block answerOps) guardedText)
def pairProgram (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered pairText) pc
def searchProgram (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered searchText) pc

theorem pair_clean : coinFree (lowered pairText) = true := rfl
theorem search_clean : coinFree (lowered searchText) = true := rfl
theorem pair_size : (lowered pairText).size = 32 := rfl
theorem search_size : (lowered searchText).size = 129 := rfl

def writerTicks (d cost : ℕ) := d * (cost+4+3) + 3
def pairTicks (c n : ℕ) := 5 + writerTicks (c*n) 18
def copyTicks (n : ℕ) := 2 + writerTicks n 2
def emptyTicks (n : ℕ) := 4 + writerTicks n 1
def guardTicks (c m n : ℕ) :=
  if 0 < c then 1 + (ScoreRAM.selectTicks c m n + copyTicks n) else 1 + emptyTicks n + 2
def searchTicks (c m n : ℕ) := pairTicks c n + (4 + guardTicks c m n)

theorem search_rate (c m n : ℕ) : searchTicks c m n ≤ 64*((c+1)*(m+1)*(n+1)) := by
  have hs := ScoreRAM.select_rate c m n
  have h : (c+1)*(n+1) ≤ (c+1)*(m+1)*(n+1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  rw [Nat.add_mul, Nat.mul_add c, one_mul, mul_one] at h
  unfold searchTicks guardTicks pairTicks copyTicks emptyTicks writerTicks
  split <;> omega

#print axioms pairText
#print axioms searchText
#print axioms pairProgram
#print axioms searchProgram
#print axioms rows_order
#print axioms search_rate

end CVPRelease.SparsePairs
