import ExactCVP.ReleaseFlagMulCost

/-!
# Reusing the return in a second right multiplication

A caller may compute the next right factor between calls. Its intervening
text has its own instruction budget and write set. It supplies the next
six-word header and retains the two output arrays of the first call.
The second multiplication consumes those arrays with their proved widths.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

variable {e c wt : ℕ} {T : Tiny.Change n} {v : Mem}

/-- The packed view respects the order of right multiplication. -/
theorem multiply_assoc (X : Data m n) (V T : Tiny.Change n) :
    GramRebase.multiply (GramRebase.multiply X V) T = GramRebase.multiply X (V*T) := by
  have view : rowsOf (GramRebase.multiply X V) = rowsOf X * V := by
    ext r j
    exact cell_eq X V j r
  funext j r
  rw [cell_eq, view, Matrix.mul_assoc, cell_eq]

/-- State required at re-entry after producing a second right factor T.
Agreement is required only on the first output interval. -/
structure Reentry (d c e m : ℕ) (T : Tiny.Change n) (u v : Mem) : Prop where
  rows : v 210 = m
  cols : v 211 = n
  base : v 212 = d
  left : v 213 = square d m n
  right : v 214 = c
  dst : v 215 = e
  factor : Stored v c T
  retained : ∀ i, d ≤ i → i < frontier d m n → v i = u i

theorem Result.reuse (h : Result x a b d wx wu wv X y U V s u)
    (next : Reentry d c e m T u v) :
    Input d (square d m n) c e (GramRebase.multiply X V) y (U*V) T v := by
  have le : d ≤ square d m n := Nat.le_add_right ..
  have stop : square d m n ≤ frontier d m n := Nat.le_add_right ..
  have cols := keep_packed h.packed (u := v)
    (fun i lo hi => next.retained i lo (hi.trans_le stop))
  refine ⟨⟨next.rows,next.cols,next.base,next.right,next.dst,cols,next.factor⟩,next.left,?_⟩
  intro r j
  have := Edge.flat_bound r j
  exact (next.retained _ (by unfold addr; omega)
    (by unfold addr frontier; omega)).trans (h.stored r j)

/-- Two copies of the same fixed multiplier around caller-supplied physical code. -/
def twiceText (middle : Text) : Text := .seq text (.seq middle text)

theorem twice_coinFree {middle : Text}
    (h : RSA.Machine.Primitives.coinFree (lowered middle) = true) :
    RSA.Machine.Primitives.coinFree (lowered (twiceText middle)) = true :=
  coinFree_seq coinFree (coinFree_seq h coinFree)

/-- This continuation consumes a verified run of the intervening producer.
It does not ask the producer to establish either of the new products. -/
def Between (W : Window) (middle : Text) (budget : ℕ) (E : Finset ℕ)
    (x a b d c e wx wu wv : ℕ) (X : Data m n) (y : Column m) (U V T : Tiny.Change n)
    (s : Mem) : Prop :=
  ∀ u, SameOutside (writes d m n) s u → Result x a b d wx wu wv X y U V s u →
    Runs W middle u budget E (Reentry d c e m T u)

variable {middle : Text} {budget : ℕ} {E : Finset ℕ}

/-- The first pass ends before the second destination, and the second
call can use either an old or a newly allocated right factor. -/
theorem twice_run (l : Layout x a b d m n) (hc : 257 < c) (ctop : c+n*n ≤ e)
    (order : frontier d m n ≤ e) (room : frontier e m n ≤ W.hi)
    (h : Input x a b d X y U V s) (hx : GramRAM.Small wx X y)
    (hu : FitsTable wu U) (hv : FitsTable wv V) (ht : FitsTable wt T)
    (wide : width n (productWidth n wx wv) (productWidth n wu wv) wt ≤ (W.env 0).width)
    (mid : Between W middle budget E x a b d c e wx wu wv X y U V T s) :
    Runs W (twiceText middle) s (ticks m n + (budget + ticks m n))
      (writes d m n ∪ (E ∪ writes e m n)) (fun z =>
        GramRAM.Packed z e (GramRebase.multiply X (V*T)) y ∧
        Stored z (square e m n) (U*(V*T)) ∧
        GramRAM.Small (productWidth n (productWidth n wx wv) wt)
          (GramRebase.multiply X (V*T)) y ∧
        FitsTable (productWidth n (productWidth n wu wv) wt) (U*(V*T)) ∧
        z 216 = square e m n ∧ z 217 = frontier e m n) := by
  have high := l.high
  have le : square d m n ≤ e := (Nat.le_add_right ..).trans order
  have next : Layout d (square d m n) c e m n :=
    ⟨high,by unfold square; omega,hc,le,order,ctop⟩
  have firstRoom : frontier d m n ≤ W.hi :=
    order.trans ((Nat.le_add_right e ((n+1)*m)).trans (next.basis room).room)
  have firstWide : width n wx wu wv ≤ (W.env 0).width := by
    unfold width productWidth at wide ⊢
    omega
  apply (run l firstRoom h hx hu hv firstWide).seq
  intro t ft first
  apply (mid t ft first).seq
  intro r _ entry
  apply (run next room (first.reuse entry) first.small first.fits ht wide).result
  intro z _ last
  rw [← multiply_assoc, ← Matrix.mul_assoc]
  exact ⟨last.packed,last.stored,last.small,last.fits,last.ptr,last.next⟩

#print axioms multiply_assoc
#print axioms Result.reuse
#print axioms twiceText
#print axioms twice_coinFree
#print axioms twice_run

end CVPRelease.FlagMul

