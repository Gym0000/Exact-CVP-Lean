import ExactCVP.ReleaseOrderSide

/-! # Relocation and allocation for both orders of a dense call -/
namespace CVPRelease.OrderPair
open LinftySVP.Algorithm (Program State Memory)
open Spec (Coeff)
open DenseFeed (Side Source Input)
open OrderFrame (Pass free Ready startCode betweenCode finishCode Separate)
open OrderSide (SignedData)
variable {m n : ℕ}

def atFree (d : Source m n) (f : ℕ) : Source m n := {d with F := f}

def left (pc : ℕ) := pc+44
def middle (pc : ℕ) (Z : Program) := OrderSide.next (left pc) Z
def right (pc : ℕ) (Z : Program) := middle pc Z+49
def last (pc : ℕ) (Z : Program) := OrderSide.next (right pc Z) Z
def finish (pc : ℕ) (Z : Program) := last pc Z + 49

def program (pc : ℕ) (Z : Program) := startCode ++
  (OrderSide.program .forward (left pc) Z ++ (betweenCode ++
    (OrderSide.program .reverse (right pc Z) Z ++ finishCode)))

theorem length (pc : ℕ) (Z : Program) : (program pc Z).length = 6744 + 32*Z.length := by
  simp only [program,List.length_append,OrderSide.length,OrderFrame.lengths.1,
    OrderFrame.lengths.2.1,OrderFrame.lengths.2.2];omega

theorem end_eq (pc : ℕ) (Z : Program) : finish pc Z = pc+(program pc Z).length := by
  rw [length,finish,last,right,middle,left,OrderSide.next,OrderSide.next];omega

structure Sites (P Z : Program) (pc : ℕ) : Prop where
  save : Guest.Placed P pc startCode
  first : Guest.Placed P (left pc) (OrderSide.program .forward (left pc) Z)
  store : Guest.Placed P (middle pc Z) betweenCode
  second : Guest.Placed P (right pc Z) (OrderSide.program .reverse (right pc Z) Z)
  close : Guest.Placed P (last pc Z) finishCode

variable {d : Source m n} {P Z : Program} {s a b : State} {u v : Memory}
    {pc f k w : ℕ} {o : Side} {x : Option (Coeff n)}

theorem sites (site : Guest.Placed P pc (program pc Z)) : Sites P Z pc := by
  unfold program at site
  have l := Compile.placed_right site
  rw [OrderFrame.lengths.1] at l
  have md := Compile.placed_right l
  rw [OrderSide.length] at md
  have r := Compile.placed_right md
  rw [OrderFrame.lengths.2.1] at r
  have z := Compile.placed_right r
  rw [OrderSide.length] at z
  exact ⟨Compile.placed_left site,Compile.placed_left l,Compile.placed_left md,Compile.placed_left r,z⟩

theorem input_at (h : Input d u) (r : Ready d.F f u v) : Input (atFree d f) v := by
  have grow : d.F ≤ f := (Nat.le_add_right ..).trans r.room
  have up {x l : ℕ} (p : DenseFeed.Region d.F x l) : DenseFeed.Region f x l :=
    ⟨p.high,p.bound.trans grow⟩
  have l := h.layout
  refine ⟨h.dense,⟨up l.xs,up l.ys,up l.shift,up l.matrix,up l.target⟩,?_,?_,r.clean⟩
  · have a := h.arrays.keep l r.prior
    exact ⟨a.xs,a.ys,a.shift,a.matrix,a.target⟩
  · have old := h.words
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,r.ptr,?_,?_,?_⟩
    all_goals rw [r.bank _ (by unfold OrderFrame.Caller; decide) (by decide)]
    exacts [old.num,old.rank,old.q,old.h,old.countX,old.countY,old.X,old.Y,old.shift,
      old.matrix,old.target,old.quota]

theorem bounds (b : SignedData d w) (f : ℕ) : SignedData (atFree d f) w :=
  ⟨b.rows,b.other,b.shift,b.matrix,b.target⟩

theorem separate (h : OrderSide.Answer d o w Z a x b) (lo : free k ≤ d.F) :
    Separate k b.mem x := by
  intro z eq
  obtain ⟨f,_,done⟩ := h.done
  subst x
  have hit : b.mem 183 = 1 := done.row.1
  exact .inr ((show k+4 ≤ free k by unfold free;omega).trans (lo.trans (h.owns hit)))

def extra (d : Source m n) (o : Side) (w : ℕ) := m+GroupKernel.growth (d.gate o) w
def cut (d : Source m n) (w : ℕ) := free d.F + extra d .forward w
def cap (d : Source m n) (w : ℕ) := cut d w + extra d .reverse w

theorem endAt_eq (d : Source m n) (o : Side) (w f : ℕ) :
    OrderSide.endAt (atFree d f) o w = f + extra d o w := by
  rw [OrderSide.endAt,extra,← Nat.add_assoc];rfl

/-- A proof-only finite maximum over the possible natural frontiers.
There is no scan of the reserved space in the program. -/
def upper (d : Source m n) (o : Side) (Z : Program) (L K w pc G : ℕ) :=
  (Finset.range (G+1)).sup fun f => OrderSide.price (atFree d f) o Z L K w pc

theorem upper_bound (d : Source m n) (o : Side) (Z : Program) (L K w pc : ℕ) {G f : ℕ}
    (le : f ≤ G) : OrderSide.price (atFree d f) o Z L K w pc ≤ upper d o Z L K w pc G :=
  Finset.le_sup (f:=fun i => OrderSide.price (atFree d i) o Z L K w pc)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le))

#print axioms program
#print axioms end_eq
#print axioms sites
#print axioms input_at
#print axioms separate
#print axioms endAt_eq
end CVPRelease.OrderPair
