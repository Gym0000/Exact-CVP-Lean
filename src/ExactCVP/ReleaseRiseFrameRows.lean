import ExactCVP.ReleaseRiseFrameControl

/-! # The selected table becomes the next child -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

/-- The address interval concerns just the live rows. It can be empty
both at count zero and at stride zero. -/
structure Rows (G R : ℕ) (xs : List (Coeff k)) (m : Memory) : Prop where
  high : 257 ≤ R
  room : R + xs.length*k ≤ G
  cells : Edge.TableAt m R xs.get

structure Selected (F G R : ℕ) (xs : List (Coeff k)) (b : Memory) : Prop
    extends Rows G R xs b where
  grows : F+9 ≤ G
  clean : Guest.Clean G b
  free : b 113 = (G : ℤ)
  base : b 218 = (R : ℤ)
  count : b 41 = (xs.length : ℤ)

structure Child (G R : ℕ) (xs : List (Coeff k)) (m : Memory) : Prop extends Rows G R xs m where
  base : m 167 = (R : ℤ)
  count : m 168 = (xs.length : ℤ)

/-- The data for the next ascent step, with the old descriptor count
restored separately from the new table count. -/
structure Output (F G R : ℕ) (m : Memory) (xs : List (Coeff k)) (v : Memory) : Prop
    extends Restored m v, Child G R xs v where
  grows : F+9 ≤ G
  next : Input G v
  saved : Saved F m v

def readback (k : ℕ) (v : Memory) : List (Coeff k) :=
  List.ofFn (Edge.tableView v (v 167).toNat (v 168).toNat k)

theorem Child.read (h : Child G R xs v) : readback k v = xs := by
  rw [readback,h.base,h.count,Int.toNat_natCast,Int.toNat_natCast]
  have eq : Edge.tableView v R xs.length k = xs.get :=
    funext fun i => funext (h.cells i)
  rw [eq,List.ofFn_get]

theorem Selected.read (h : Selected F G R xs b) : TrimRAM.readRows k b = xs := by
  change List.ofFn (Edge.tableView b (b 218).toNat (b 41).toNat k) = xs
  rw [h.base,h.count,Int.toNat_natCast,Int.toNat_natCast]
  have eq : Edge.tableView b R xs.length k = xs.get := funext fun i => funext (h.cells i)
  rw [eq,List.ofFn_get]

theorem Rows.keep (h : Rows G R xs m) (fr : Prior G m a) : Rows G R xs a := by
  refine ⟨h.high,h.room,?_⟩
  intro i j
  have pos := Edge.flat_bound i j
  have := h.room
  have := h.high
  exact (fr (R+i.val*k+j.val) (by omega) (by omega)).trans (h.cells i j)

theorem Call.child (q : Call F m a) (old : Child F R xs m) : Child (F+9) R xs a := by
  have rows := old.toRows.keep q.prior
  exact ⟨⟨rows.high,rows.room.trans (Nat.le_add_right ..),rows.cells⟩,
    (q.ports 167 (by decide)).trans old.base,(q.ports 168 (by decide)).trans old.count⟩

theorem Return.output (q : Return F m b v) (h : Selected F G R xs b) :
    Output F G R m xs v := by
  have := q.saved.high
  have := h.grows
  have high (i : ℕ) (lo : 257 ≤ i) := q.high i (by omega)
  exact ⟨q.toRestored,⟨h.toRows.keep (fun i lo _ => high i lo),
    q.rows.trans h.base,q.count.trans h.count⟩,h.grows,
    ⟨by omega,q.frontier.trans h.free,fun i lo => (high i (by omega)).trans (h.clean i lo)⟩,
    q.saved⟩

theorem Selected.width (h : Selected F G R xs b) :
    outputWidth b = max (addressBits G) (addressBits xs.length) := by
  have le : addressBits R ≤ addressBits G :=
    Nat.size_le_size ((Nat.le_add_right ..).trans h.room)
  rw [outputWidth,h.free,h.base,h.count,Address.cast_bits,Address.cast_bits,Address.cast_bits,
    ← max_assoc,max_eq_left le]

theorem Selected.charge (h : Selected F G R xs b) :
    copyCost b = 69 + addressBits G + addressBits R + addressBits xs.length := by
  rw [copyCost,h.free,h.base,h.count,Address.cast_bits,Address.cast_bits,Address.cast_bits]

/-- At every stride, including zero, all row digits in the live part
of the returned array come from the selected coefficients. -/
theorem Output.words (h : Output F G R m xs v) :
    WordsAt v R (cw xs) := (PeelRAM.words_iff ..).mpr h.cells

theorem Output.frame (h : Output F G R m xs v) :
    Prior F m v ∧ v 159 = (F : ℤ) ∧ v 164 = (G : ℤ) ∧ v 167 = (R : ℤ) ∧
    v 168 = (xs.length : ℤ) ∧ readback k v = xs ∧ Guest.Clean G v :=
  ⟨h.saved.prior,h.saved.anchor,h.next.free,h.base,h.count,h.toChild.read,h.next.clean⟩

theorem Kept.trans (h : Kept F m a) (g : Kept F a b) : Kept F m b :=
  ⟨g.anchor.trans h.anchor,fun j lo hi => (g.heap j lo hi).trans (h.heap j lo hi)⟩

#print axioms readback
#print axioms Child.read
#print axioms Selected.read
#print axioms Selected.width
#print axioms Call.child
#print axioms Return.output
#print axioms Output.words
#print axioms Output.frame

end CVPRelease.RiseFrame
