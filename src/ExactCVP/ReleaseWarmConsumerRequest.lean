import ExactCVP.ReleaseImageLocal
import ExactCVP.ReleaseListInstall
import ExactCVP.ReleaseHotWords
import ExactCVP.ReleaseListHeaders
import ExactCVP.ReleaseOriginalCast
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseLinkRate

/-!
# The numerical request at a warm LIST entry

The cursor on entry to setup is `f`. The two calls share the original wire
and movement table, including their addresses. Only the cleared data, packed
columns and cache are selected by the side. Neither the incoming scratch
words nor the contents of a previous output table are parameters of the bill.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (Memory Program State)
open CVP.Parameters (Schedule hot labels table)
open Spec (Basis Coeff)
open Greedy (Tapes)
open ReleaseImage (current hotArgs)
open ListHeaders (Side)
open TapeRAM (Tape)
open HotPair (atFree listPC)
open RootReturn (Data)

variable {m n p f J F g a pc grant time d : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {side : Side} {P : Program} {D : Data m n}

/-- The raw numerators and denominators are copied without reduction.
In particular the margin uses the cold numerator and denominator. -/
def request (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (u q : Grid.Width) (w : Tape n) (p f : ℕ)
    (side : Side) : Data m n :=
  let B := current A x
  let v := side.view f B t w
  { A := B, t := side.query B t w, us := us
    fields := p, matrix := v.matrix, target := v.target, moves := CanonRows.nextFree p m n
    d := hot c n, a := table n, x := q.1, y := q.2
    b := ((labels c n * u.1 : ℕ) : ℤ), q := (u.2 : ℤ) }

/-- These are precisely the arguments in the quantifier of `HotPair.Budget`.
The caller's old cursor J is replaced by the current LIST cursor F. -/
def args (c : Schedule) (n N J : ℕ) (u q : Grid.Width) (p f F : ℕ) (m : ℕ)
    (side : Side) : ListHeaders.Args :=
  side.args p f m n (atFree (hotArgs c n N J u q) F)

/-- Equality of the entire movement list suffices, even on arbitrary memory. -/
theorem request_eq (s : Memory)
    (rows : (ListInvoke.request (args c n us.length J u q p f F m side)
      (side.view f (current A x) t w) (current A x) (side.query (current A x) t w) s).us = us) :
    ListInvoke.request (args c n us.length J u q p f F m side)
      (side.view f (current A x) t w) (current A x) (side.query (current A x) t w) s =
      request c A t x us u q w p f side := by
  change MoveStream.read s n (CanonRows.nextFree p m n) us.length = us at rows
  simp only [ListInvoke.request, args, Side.args, atFree, hotArgs, rows, request]

theorem issued (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (u q : Grid.Width) (w : Tape n) (p f J : ℕ) (side : Side) :
    ListSpine.issued (request c A t x us u q w p f side) =
      HotPair.law side (current A x) t w (hotArgs c n us.length J u q) us := by
  rw [ListSpine.issued, ListSpine.variance_eq]
  rfl

/-- All six occupied intervals of the input lie below the new cursor.
The first interval is just the basis portion of the original CVP wire. -/
structure Layout (D : Data m n) (F g a : ℕ) : Prop where
  high : 265 ≤ F
  fields : 258 ≤ D.fields
  matrix : 258 ≤ D.matrix
  target : 258 ≤ D.target
  moves : 257 ≤ D.moves
  columns : 265 ≤ g
  cache : 265 ≤ a
  fieldsEnd : D.fields + (Spec.basisFields D.A).length ≤ F
  matrixEnd : D.matrix + m*n ≤ F
  targetEnd : D.target + m ≤ F
  movesEnd : D.moves + D.us.length*n ≤ F
  columnsEnd : g + (n+1)*m ≤ F
  cacheEnd : a + CacheRAM.cells n ≤ F

/-- Binary widths, including the post-header PC and the permitted return frontier. -/
structure Sizes (D : Data m n) (F g a pc grant d : ℕ) : Prop where
  fields : D.fields.size ≤ d
  matrix : D.matrix.size ≤ d
  target : D.target.size ≤ d
  moves : D.moves.size ≤ d
  columns : g.size ≤ d
  cache : a.size ≤ d
  cursor : F.size ≤ d
  limit : (F+grant).size ≤ d
  site : pc.size ≤ d

theorem Layout.sizes (h : Layout D F g a) (cap : (F+grant).size ≤ d) (loc : pc.size ≤ d) :
    Sizes D F g a pc grant d := by
  have front := (Nat.size_le_size (Nat.le_add_right F grant)).trans cap
  have small {i k : ℕ} (endAt : i+k ≤ F) : i.size ≤ d :=
    (Nat.size_le_size (Nat.le_of_add_right_le endAt)).trans front
  exact ⟨small h.fieldsEnd, small h.matrixEnd, small h.targetEnd, small h.movesEnd,
    small h.columnsEnd, small h.cacheEnd, front, cap, loc⟩

/-- One bill for all physical entries with these numerical data and this PC.
In particular the existential is outside the quantification over states. -/
def Priced (P : Program) (D : Data m n) (F g a pc grant time : ℕ) : Prop :=
  ∃ b : ListInvoke.Bill,
    (∀ s : State, s.pc = pc → ∀ h : ListSpine.Entry D F g a s,
      ListSpine.Budget D F g a b.unit b.growth P s ∧
      ListSpine.RootBudget h P b.growth b.original b.extra) ∧
    ListSpine.HotFee D F b.extra (F+grant) b.finish pc ∧
    ListSpine.price D F g a b.unit b.growth pc + b.original + b.finish ≤ time

/-- The sole LIST pricing premise for one fixed tag. The side fixes the
request and instruction site. The three allocator parameters are arbitrary
subject to the input intervals and binary bounds. -/
def Numerical (P : Program) (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (us : List (Coeff n)) (u q : Grid.Width) (w : Tape n)
    (p f pc d grant time : ℕ) : Prop :=
  ∀ (side : Side) (D : Data m n), D = request c A t x us u q w p f side →
    ∀ F g a, Layout D F g a → Sizes D F g a (listPC side pc + 24) grant d →
      Priced P D F g a (listPC side pc + 24) grant time

#print axioms request
#print axioms args
#print axioms request_eq
#print axioms issued
#print axioms Layout.sizes
#print axioms Priced
#print axioms Numerical

end CVPRelease.WarmConsumer
