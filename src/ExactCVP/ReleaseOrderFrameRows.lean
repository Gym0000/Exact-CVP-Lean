import ExactCVP.ReleaseOrderFrameRun

/-!
# Rows that survive descriptor publication

An output row may be shared or even overlap a descriptor. A write into
a row is harmless exactly when the written value is the required entry.
These conditions concern the two return memories only.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)
open ScoreFold (Reply Slot StreamAt value attach)

variable {F p f g n w v j d : ℕ} {m a b c s u t : Memory} {q : Pass}
  {x y : Option (Coeff n)} {W : Window}

/-- Attach the actual row address supplied by a successful orientation. -/
def reply (b : Memory) (x : Option (Coeff n)) : Reply n :=
  x.map fun z => ((b 184).toNat, z)

theorem value_reply (b : Memory) (x : Option (Coeff n)) : value (reply b x) = x := by
  cases x <;> rfl

/-- The output row of b still resides at its original address in t. -/
def Intact (b t : Memory) (x : Option (Coeff n)) : Prop :=
  ∀ z, x = some z → Edge.RowAt t (b 184).toNat z

/-- Check the effect of writing the two fields of s at d on a row of b. -/
def Agrees (d : ℕ) (s b : Memory) (x : Option (Coeff n)) : Prop :=
  ∀ z, x = some z → ∀ i : Fin n,
    ((b 184).toNat+i.val = d → s 183 = z i) ∧
    ((b 184).toNat+i.val = d+1 → s 184 = z i)

/-- The first row must survive both publications. The second is observed
after the first publication, so only the second write can affect it. -/
structure Compatible (F : ℕ) (b s : Memory) (x y : Option (Coeff n)) : Prop where
  first : Agrees F b b x
  later : Agrees (F+2) s b x
  second : Agrees (F+2) s s y

/-- A simple sufficient condition, allowing rows in the old prefix. -/
def Separate (F : ℕ) (b : Memory) (x : Option (Coeff n)) : Prop :=
  ∀ z, x = some z → (b 184).toNat + n ≤ F ∨ F+4 ≤ (b 184).toNat

theorem Separate.agrees (h : Separate F b x) (s : Memory) (left : F ≤ d) (right : d+2 ≤ F+4) :
    Agrees d s b x := by
  intro z e i
  have := h z e
  constructor <;> intro eq <;> omega

theorem Compatible.of_separate (one : Separate F b x) (two : Separate F s y) :
    Compatible F b s x y :=
  ⟨one.agrees _ le_rfl (by omega), one.agrees _ (by omega) le_rfl,
    two.agrees _ (by omega) le_rfl⟩

theorem Compatible.missing (F : ℕ) (b s : Memory) (n : ℕ) :
    Compatible F b s (none : Option (Coeff n)) none :=
  by constructor <;> intro _ e <;> cases e

theorem Completed.payload (h : Completed p f w a b x) {z : Coeff n} (e : x = some z) :
    265 ≤ (b 184).toNat ∧ (b 184).toNat+n ≤ f ∧
      Edge.RowAt b (b 184).toNat z ∧ Edge.Fits w z := by
  subst x
  obtain ⟨_, r, addr, lo, hi, data, fit⟩ := h.row
  rw [addr, Int.toNat_natCast]
  exact ⟨lo, hi, data, fit⟩

theorem Completed.intact (h : Completed p f w a b x) : Intact b b x :=
  fun _ e => (h.payload e).2.2.1

theorem Completed.preserve (h : Completed p f w a b x) (old : Intact b c x)
    (next : Completed f g v c s y) : Intact b s x := by
  intro z e i
  obtain ⟨lo, hi, _⟩ := h.payload e
  exact (next.prior _ (by omega) (by omega)).trans (old z e i)

theorem Published.preserve (out : Published q F g m s t) (h : Completed p f w a b x)
    (old : Intact b s x) (ok : Agrees (F+offset q) s b x) : Intact b t x := by
  intro z e i
  obtain ⟨tag, ptr⟩ := ok z e i
  by_cases left : (b 184).toNat+i.val = F+offset q
  · rw [left, out.pair.tag, tag left]
  by_cases right : (b 184).toNat+i.val = F+offset q+1
  · rw [right, out.pair.ptr, ptr right]
  have lo := (h.payload e).1
  exact (out.outside _ (by omega) (by omega)).trans (old z e i)

theorem Completed.slot (h : Completed p f w a b x) (pair : PairAt d b t)
    (row : Intact b t x) (room : f ≤ W.hi) (wide : w ≤ v) : Slot W v t d (reply b x) := by
  cases x with
  | none => exact ⟨pair.tag.trans h.row.1, fun _ e => nomatch e⟩
  | some z =>
    obtain ⟨lo, hi, _, fit⟩ := h.payload rfl
    refine ⟨pair.tag.trans h.row.1, ?_⟩
    intro y eq
    change some ((b 184).toNat, z) = some y at eq
    cases eq
    refine ⟨?_, ⟨by change 258 ≤ (b 184).toNat; omega, hi.trans room, row z rfl⟩,
      fun i => (fit i).trans wide⟩
    obtain ⟨_, r, addr, _⟩ := h.row
    change t (d+1) = ((b 184).toNat : ℤ)
    rw [pair.ptr, addr, Int.toNat_natCast]

theorem intact_of_slot (slot : Slot W w t d (reply b x)) : Intact b t x := by
  intro z e
  subst x
  exact (slot.payload ((b 184).toNat, z) rfl).2.1.data

theorem Intact.agrees (h : Intact b t x) (pair : PairAt d s t) : Agrees d s b x := by
  intro z e i
  have data := h z e i
  constructor
  · intro eq
    rw [eq, pair.tag] at data
    exact data
  · intro eq
    rw [eq, pair.ptr] at data
    exact data

theorem attach_pair (left : PairAt F b t) (right : PairAt (F+2) s t)
    (x y : Option (Coeff n)) : attach t F [x,y] = [reply b x, reply s y] := by
  cases x <;> cases y <;> simp only [attach, reply, left.ptr, right.ptr, Option.map_some,
    Option.map_none]

#print axioms reply
#print axioms value_reply
#print axioms Separate.agrees
#print axioms Compatible.of_separate
#print axioms Compatible.missing
#print axioms Completed.payload
#print axioms Completed.intact
#print axioms Completed.preserve
#print axioms Published.preserve
#print axioms Completed.slot
#print axioms intact_of_slot
#print axioms Intact.agrees
#print axioms attach_pair

end CVPRelease.OrderFrame
