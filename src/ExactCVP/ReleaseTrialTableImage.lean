import ExactCVP.ReleaseTrialTableRows

/-! # The table reader and the law of the returned memory -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory Program State WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule cold hot)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open GridSwitch (upperBase next)
open TurnTable (requests read encode Request)

variable {m n X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s z : State} {v : Memory}

structure Image (B : Basis m n) (c : Schedule) (X : ℕ) (v : Memory) : Prop where
  arrays : Arrays B c X v
  out : TurnTable.Result X (coldPairs B c).length (upperBase B c X)
    (hotPairs B c).length (copies c n) (next B c X) v

/-- All five source ports and the three return ports are signed words. -/
theorem Image.header (h : Image B c X v) :
    v 131 = (X:ℤ) ∧ v 132 = ((coldPairs B c).length:ℤ) ∧
    v 119 = (upperBase B c X:ℤ) ∧ v 115 = ((hotPairs B c).length:ℤ) ∧
    v 125 = (copies c n:ℤ) ∧ v 150 = (next B c X:ℤ) ∧ v 151 = (total B c:ℤ) ∧
    v 212 = ((next B c X + 3*total B c:ℕ):ℤ) :=
  ⟨h.out.args.coldBase,h.out.args.cold,h.out.args.hotBase,h.out.args.hot,h.out.args.copies,
    h.out.base,h.out.length,h.out.next⟩

/-- The stored triples can also be specified using only observed words. -/
theorem Image.stored (h : Image B c X v) :
    let rs := requests (v 131).toNat (v 132).toNat (v 119).toNat (v 115).toNat (v 125).toNat
    WordsAt v (v 150).toNat (encode rs) ∧ read v = rs ∧
    (v 151).toNat = rs.length ∧ (v 212).toNat = (v 150).toNat + (encode rs).length := by
  dsimp only
  have a := h.out.args
  rw [a.coldBase,a.cold,a.hotBase,a.hot,a.copies,h.out.base,h.out.length,h.out.next]
  simp only [Int.toNat_natCast, TurnTable.requests_length, TurnTable.encoded_length]
  exact ⟨h.out.table,h.out.read_eq,trivial,trivial⟩

theorem Image.counts (h : Image B c X v) :
    0 < v 125 ∧ 0 < v 151 ∧
    (read v).length = total B c ∧
    (read v).map Request.kind = List.replicate (coldPairs B c).length 1 ++ [0] ++
      List.replicate (JoinEnvelope.repetitions B c) 2 ∧
    ((read v).map Request.kind).count 0 = 1 := by
  have pos : 0 < total B c := by rw [total_eq]; omega
  have num : (hotPairs B c).length = (GridSolve.positions B (hot c n)).length :=
    (lengths B c).2
  refine ⟨?_,?_,h.out.read_eq ▸ ?_,?_,h.out.one_fallback⟩
  · rw [h.out.args.copies]; exact_mod_cast copies_pos c n
  · rw [h.out.length]; exact_mod_cast pos
  · exact TurnTable.requests_length ..
  · rw [h.out.kinds, (lengths B c).1, num, Nat.mul_assoc]
    rfl

/-- This equality is a list equality for arbitrary observations of raw
fractions. Equal occurrences still have separate positions. -/
theorem Image.decode (h : Image B c X v) {α : Type*}
    (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (a : α) :
    TurnTable.decode v D H a = (coldPairs B c).map D ++ a ::
      (coldPairs B c).flatMap fun i =>
        (hotPairs B c).flatMap fun j => List.replicate (v 125).toNat (H i j) := by
  rw [h.arrays.values.2.2]
  exact h.out.decode_eq h.arrays.coldWords h.arrays.hotWords D H a

/-- Interpret the actual descriptors with both argument families, the
movement prefixes, and the margin read from this same memory. -/
noncomputable def actions (B : Basis m n) (t : Fin m → ℚ) (v : Memory)
    (search : Warm.Search n PMF) :=
  TurnTable.actions v (GridArgs.directCall B t RecPlan.fair v)
    (fun p => GridArgs.hotTrial B t RecPlan.fair v search (GridArgs.margin v p)) 0

noncomputable def walk (B : Basis m n) (t : Fin m → ℚ) (v : Memory)
    (c : Schedule) (Z : Program) (T : ℕ → ℕ) :=
  (FirstFold.seqP (actions B t v (GridSolve.search B t c Z T))).map (CleanList.choose B t)

theorem Image.actual (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    actions B t v search = Positions.actual B t v search := by
  obtain ⟨xs,ys,k⟩ := h.arrays.values
  rw [actions, h.out.laws h.arrays.coldWords h.arrays.hotWords, Positions.actual, xs, ys, k]

theorem Image.chronological (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    actions B t v search =
      (Positions.firstList v).map (GridArgs.directCall B t RecPlan.fair v) ++ PMF.pure 0 ::
        (Positions.firstList v).flatMap fun p =>
          (Positions.secondList v).flatMap fun q => List.replicate (v 125).toNat
            (GridArgs.hotTrial B t RecPlan.fair v search (GridArgs.margin v p) q) := by
  rw [h.actual]
  rfl

theorem Image.turns (h : Image B c X v) (rows : Rows B c us X v)
    (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    actions B t v search = GridOrder.turns B t c us search := by
  have ctr := rows.registers.1.counters
  have eq := rows.samples.turns_eq t search ctr
  rw [GridArgs.turns, GridArgs.coldScales, GridArgs.hotScales, ctr.lower, ctr.upper,
    Int.toNat_natCast, Int.toNat_natCast] at eq
  have xs : Positions.firstList v = GridSolve.positions B (cold c n) :=
    h.arrays.values.1.trans (TurnTable.accepted_eq ..)
  have ys : Positions.secondList v = GridSolve.positions B (hot c n) :=
    h.arrays.values.2.1.trans (TurnTable.accepted_eq ..)
  rw [h.actual, Positions.actual, xs, ys]
  exact eq

theorem Image.action_count (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    (actions B t v search).length = (v 151).toNat := by
  rw [actions, TurnTable.actions, TurnTable.decode, List.length_map, h.counts.2.2.1,
    h.out.length, Int.toNat_natCast]
  rfl

/-- The consumer can recover all bases and lengths directly from the
returned registers. The previous witness retains the entry frame and cost. -/
structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) : Prop where
  previous : ∃ s, Positions.Ready c A t x us s ∧ z.pc = s.pc+57 ∧ z.mem 150 = s.mem 212 ∧
    SameOutside (TurnTable.writes (s.mem 212).toNat (z.mem 151).toNat) s.mem z.mem ∧
    z.time ≤ s.time + price c s.pc n (cvpBits A t).length
  image : Image (replay A x n).basis c (z.mem 131).toNat z.mem
  rows : Rows (replay A x n).basis c us (z.mem 131).toNat z.mem
  live : z.halted = false
  well : WellFormed z
  clean : Guest.Clean (z.mem 212).toNat z.mem
  bound : (z.mem 212).toNat.size ≤ pointers c n (cvpBits A t).length

theorem Ready.frame (h : Ready c A t x us z) :
    ∃ s, Positions.Ready c A t x us s ∧ z.mem 150 = s.mem 212 ∧
      ∀ j, 257 ≤ j → (j < (z.mem 150).toNat ∨ (z.mem 212).toNat ≤ j) → z.mem j = s.mem j := by
  obtain ⟨s,entry,_,base,fr,_⟩ := h.previous
  rw [← base,h.image.out.base,h.image.out.length,Int.toNat_natCast,Int.toNat_natCast] at fr
  have keep := TurnTable.preserved h.image.arrays.frontier fr
  refine ⟨s,entry,base,?_⟩
  rw [h.image.out.base,h.image.out.next,Int.toNat_natCast,Int.toNat_natCast]
  exact fun j hi hj => hj.elim (keep.earlier j hi) (keep.later j)

theorem Ready.actions_eq (h : Ready c A t x us z) (entry : Positions.Ready c A t x us s)
    (search : Warm.Search n PMF) :
    actions (replay A x n).basis t z.mem search =
      Positions.actual (replay A x n).basis t s.mem search :=
  (h.image.turns h.rows t search).trans (entry.turns search).symm

theorem Ready.law (h : Ready c A t x us z) (entry : Positions.Ready c A t x us s)
    (Z : Program) (T : ℕ → ℕ) :
    walk (replay A x n).basis t z.mem c Z T =
      Positions.walk (replay A x n).basis t s.mem c Z T := by
  rw [walk, h.actions_eq entry]
  rfl

#print axioms Image.header
#print axioms Image.stored
#print axioms Image.counts
#print axioms Image.decode
#print axioms actions
#print axioms walk
#print axioms Image.actual
#print axioms Image.chronological
#print axioms Image.turns
#print axioms Image.action_count
#print axioms Ready.frame
#print axioms Ready.actions_eq
#print axioms Ready.law
end CVPRelease.TrialTable
