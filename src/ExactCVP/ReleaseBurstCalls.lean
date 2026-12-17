import ExactCVP.ReleaseBurstBudget

/-! Interface to the chronological outer traversal. Each burst can occupy
any location in one caller program, including a reused loop body. The parent
supplies the path from a burst return to the next entry or final cursor. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {L C t : ℕ} {P : Program} {s z y : State} {E : Finset ℕ}
variable {e : Request u} {es : List (Request u)}

/-- What the caller must establish at one entry. -/
structure Entry (w : Window) (L : ℕ) (P : Program) (e : Request u) (B q : ℕ) (s : State) : Prop where
  layout : Layout w e.p e.row.size q B
  input : Input e.p e.row e.i e.right B q s.mem
  fits : Fits w e.i (e.row.toList.take B)
  live : s.halted = false
  code : At P s.pc (fragment ctl (lowered burst) s.pc)
  limit : s.pc + (lowered burst).size ≤ L

theorem Entry.run (h : Entry w L P e B q s) :
    ∃ z, Placed w L P s e.p e.row e.i e.right B q z :=
  burst_placed h.layout h.input h.fits h.live h.code h.limit

/-- A charged path of the parent, with its own write set. It can append
to a side array, set up the next row and jump to any placement. -/
structure Link (w : Window) (L : ℕ) (P : Program) (E : Finset ℕ)
    (z y : State) (t : ℕ) : Prop where
  span : Span w L P z y t
  writes : WritePrefix P z t E

theorem Link.skip (w : Window) (L : ℕ) (P : Program) (E : Finset ℕ) (z : State) :
    Link w L P E z z 0 :=
  ⟨⟨rfl,by intro j hj; omega,by simp⟩,by intro j hj; omega⟩

theorem Link.of_returned {code : Text} {post : Memory → Prop}
    (h : Groups.Returned w L P z code C E post y t) : Link w L P E z y t :=
  ⟨h.span,h.writes⟩

/-- A continuation contract. C budgets only the parent's intervening
instructions. A call is justified from its inputs. Its return proof, including
the protected row and exact trace, is available to the continuation. -/
def Calls (w : Window) (L : ℕ) (P : Program) (E : Finset ℕ) :
    List (Request u) → ℕ → ℕ → State → ℕ → Prop
  | [], B, q, s, _ => s.halted = false ∧ Cursor B q s.mem
  | e :: es, B, q, s, C =>
    Entry w L P e B q s ∧
      ∀ z, Placed w L P s e.p e.row e.i e.right B q z →
        ∃ y t, t ≤ C ∧ Link w L P E z y t ∧
          Calls w L P E es (B-e.count B) (q+3*e.count B) y (C-t)

/-- The concrete intermediate states and exact number of parent clocks.
Every constituent burst comes with its actual program-counter placement,
span, write prefix and operand trace on the same program. -/
def Route (w : Window) (L : ℕ) (P : Program) (E : Finset ℕ) :
    List (Request u) → ℕ → ℕ → State → State → ℕ → Prop
  | [], B, q, s, v, t => v = s ∧ t = 0 ∧ s.halted = false ∧ Cursor B q s.mem
  | e :: es, B, q, s, v, t =>
    ∃ z y l r, t = l+r ∧ Entry w L P e B q s ∧
      Placed w L P s e.p e.row e.i e.right B q z ∧ Link w L P E z y l ∧
      Route w L P E es (B-e.count B) (q+3*e.count B) y v r

theorem Calls.realize (h : Calls w L P E es B q s C) :
    ∃ z t, t ≤ C ∧ Route w L P E es B q s z t := by
  induction es generalizing s B q C with
  | nil => exact ⟨s,0,Nat.zero_le _,rfl,rfl,h⟩
  | cons e es ih =>
    obtain ⟨entry,cont⟩ := h
    obtain ⟨z,run⟩ := entry.run
    obtain ⟨y,l,le,link,rest⟩ := cont z run
    obtain ⟨v,r,bound,tail⟩ := ih rest
    exact ⟨v,l+r,by omega,z,y,l,r,rfl,entry,run,link,tail⟩

/-- A final burst can return to the caller without executing any adapter. -/
theorem Entry.single (h : Entry w L P e B q s) (E : Finset ℕ) :
    Calls w L P E [e] B q s 0 := by
  refine ⟨h,?_⟩
  intro z ret
  exact ⟨z,0,le_rfl,Link.skip ..,ret.live,ret.value.ret.cursor⟩

/-- A batch certificate keeps both the split into actual calls and the
single joined run. The complete frame is the parent's set plus the burst
registers and the occupied part of the output buffer. -/
structure Batch (w : Window) (L : ℕ) (P : Program) (E : Finset ℕ)
    (es : List (Request u)) (B q : ℕ) (s z : State) (t : ℕ) : Prop where
  route : Route w L P E es B q s z t
  live : z.halted = false
  span : Span w L P s z (bill B es + t)
  writes : WritePrefix P s (bill B es + t) (E ∪ Burst.writes q (used B es))
  cursor : Cursor (B-used B es) (q+3*used B es) z.mem
  out : WordsAt z.mem q (encode (output B es))

theorem Batch.frame (h : Batch w L P E es B q s z t) :
    SameOutside (E ∪ Burst.writes q (used B es)) s.mem z.mem := by
  apply h.writes.frame _ le_rfl z
  rw [h.span.run]
  simp

theorem Batch.charge (h : Batch w L P E es B q s z t) (ht : t ≤ C) :
    z.time ≤ s.time + w.unit L * (8*es.length + 20*B + C) :=
  h.span.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add (bill_le ..) ht)) _)

end CVPRelease.Burst

