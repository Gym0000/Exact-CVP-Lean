import ExactCVP.ReleaseScoreFoldCode

/-! # Resident data and the optional register convention -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}

/-- Shared inputs, with exclusive upper bounds and no disjointness
requirement among read-only buffers. -/
structure Inputs (W : Window) (p q w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  xHigh : 258 ≤ p
  vHigh : 258 ≤ q
  xEnd : p + m*n ≤ W.hi
  vEnd : q + m ≤ W.hi
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (p : ℤ)
  target : s 213 = (q : ℤ)
  xs : TableAt s p (clearedX B t)
  vs : RowAt s q (clearedV B t)
  hx : FitsTable w (clearedX B t)
  hv : Fits w (clearedV B t)

theorem Inputs.room (h : Inputs W p q w B t s) : 256 < W.hi := by
  have := h.vHigh
  have := h.vEnd
  omega

/-- A row can be shared by multiple occurrences. The address of a
zero-length row may equal the exclusive endpoint. -/
structure Located (W : Window) (s : Memory) (x : Row n) : Prop where
  high : 258 ≤ x.1
  finish : x.1+n ≤ W.hi
  data : RowAt s x.1 x.2

structure Candidate (W : Window) (w : ℕ) (c : Reply n) (s : Memory) : Prop where
  tag : s 215 = flag c
  payload : ∀ x, c = some x → s 214 = (x.1 : ℤ) ∧ Located W s x ∧ Fits w x.2

/-- The absent case specifies only the flag. -/
structure Registers (B : Basis m n) (t : Fin m → ℚ) (a : Reply n) (s : Memory) : Prop where
  tag : s 216 = flag a
  payload : ∀ x, a = some x → s 217 = (x.1 : ℤ) ∧ s 218 = key B t x.2

/-- An incumbent needs only a bounded key. Its coefficients are never
loaded by the comparison. -/
structure Winner (W : Window) (w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : Reply n)
    (s : Memory) : Prop extends Registers B t a s where
  valid : ∀ x, a = some x → Located W s x ∧ bits (key B t x.2) ≤ scoreWidth w m n

theorem Candidate.empty (h : s 215 = 0) : Candidate W w (none : Reply n) s :=
  ⟨h, fun _ e => nomatch e⟩

theorem Candidate.present (h : s 215 = 1) (ptr : s 214 = (x.1 : ℤ))
    (loc : Located W s x) (fit : Fits w x.2) : Candidate W w (some x) s := by
  refine ⟨h, ?_⟩
  intro z e; cases e
  exact ⟨ptr, loc, fit⟩

theorem Winner.empty (h : s 216 = 0) : Winner W w B t none s :=
  ⟨⟨h, fun _ e => nomatch e⟩, fun _ e => nomatch e⟩

theorem Winner.present (h : Inputs W p q w B t s) (tag : s 216 = 1)
    (ptr : s 217 = (x.1 : ℤ)) (val : s 218 = key B t x.2)
    (loc : Located W s x) (fit : Fits w x.2) : Winner W w B t (some x) s := by
  refine ⟨⟨tag, ?_⟩, ?_⟩
  · intro z e; cases e
    exact ⟨ptr, val⟩
  · intro z e; cases e
    exact ⟨loc, score_bits h.hx h.hv fit⟩

/-- Decode the ABI from the actual machine memory, including the flag. -/
def readWinner (n : ℕ) (s : Memory) : Option (Coeff n) :=
  if 0 < s 216 then some (rowView s (s 217).toNat n) else none

theorem Winner.read (h : Winner W w B t a s) : readWinner n s = value a := by
  cases a with
  | none => simp [readWinner, h.tag, flag, value]
  | some x =>
    have ptr := (h.payload x rfl).1
    have row : rowView s x.1 n = x.2 := funext (h.valid x rfl).1.data
    simp [readWinner, h.tag, flag, ptr, row, value]

theorem Winner.scaled (h : Winner W w B t a s) (ha : a = some x) :
    (s 218 : ℚ) = (denominator B t : ℚ)^2 * Tiny.score B t x.2 := by
  rw [(h.payload x ha).2]
  exact score_scaled ..

/-- The loop and the two-call client may additionally write the candidate
registers, count, cursor, and constant one. -/
def clientWrites : Finset ℕ := updateWrites ∪ {214,215,221,222,224}

theorem mem_clientWrites {i : ℕ} :
    i ∈ clientWrites ↔ i ∈ updateWrites ∨ i = 214 ∨ i = 215 ∨ i = 221 ∨ i = 222 ∨ i = 224 := by
  simp only [clientWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem client_space : clientWrites.card = 22 := by decide

theorem sub_client : updateWrites ⊆ clientWrites := Finset.subset_union_left

theorem high_frame (fr : SameOutside clientWrites s y) (i : ℕ) (hi : 258 ≤ i) : y i = s i :=
  fr _ (by rw [mem_clientWrites, mem_updateWrites]; omega)

theorem Inputs.keep (h : Inputs W p q w B t s) (fr : SameOutside clientWrites s y) :
    Inputs W p q w B t y := by
  have := h.xHigh
  have := h.vHigh
  exact ⟨h.xHigh, h.vHigh, h.xEnd, h.vEnd,
    (fr 210 (by decide)).trans h.rows, (fr 211 (by decide)).trans h.cols,
    (fr 212 (by decide)).trans h.matrix, (fr 213 (by decide)).trans h.target,
    fun i j => (high_frame fr _ (by omega)).trans (h.xs i j),
    fun i => (high_frame fr _ (by omega)).trans (h.vs i), h.hx, h.hv⟩

theorem Located.keep (h : Located W s x) (fr : SameOutside clientWrites s y) : Located W y x :=
  ⟨h.high, h.finish, fun i =>
    (high_frame fr _ (h.high.trans (Nat.le_add_right ..))).trans (h.data i)⟩

theorem Winner.keep (h : Winner W w B t a s) (fr : SameOutside clientWrites s y)
    (tag : y 216 = s 216) (ptr : y 217 = s 217) (val : y 218 = s 218) :
    Winner W w B t a y := by
  refine ⟨⟨tag.trans h.tag, fun x e => ?_⟩, fun x e => ?_⟩
  · exact ⟨ptr.trans (h.payload x e).1, val.trans (h.payload x e).2⟩
  · exact ⟨(h.valid x e).1.keep fr, (h.valid x e).2⟩

theorem Candidate.keep (h : Candidate W w c s) (fr : SameOutside updateWrites s y) :
    Candidate W w c y := by
  refine ⟨(fr 215 (by decide)).trans h.tag, fun x e => ?_⟩
  obtain ⟨ptr, loc, fit⟩ := h.payload x e
  exact ⟨(fr 214 (by decide)).trans ptr, loc.keep (fr.mono sub_client), fit⟩

theorem Winner.control (h : Winner W w B t a s) : Winner W w B t a (s.update ctl 1) := by
  refine h.keep ((SameOutside.refl _ _).update (by decide) _) ?_ ?_ ?_ <;>
    simp [show ctl = 256 from rfl, Finsupp.update_apply]

theorem Inputs.scalar (h : Inputs W p q w B t s) (cand : Candidate W w (some x) s) :
    Layout W p q x.1 m n ∧ ScoreInput p q x.1 (clearedX B t) (clearedV B t) x.2 s := by
  obtain ⟨ptr, loc, _⟩ := cand.payload x rfl
  exact ⟨⟨h.xHigh, h.vHigh, loc.high, h.xEnd, h.vEnd, loc.finish⟩,
    ⟨h.rows, h.cols, h.matrix, h.target, ptr⟩, h.xs, h.vs, loc.data⟩

theorem advance_source (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    advance B t a c = a ∨ advance B t a c = c := by
  cases c with
  | none => exact .inl rfl
  | some y =>
    cases a with
    | none => exact .inr rfl
    | some x => rw [advance]; split <;> simp

theorem Winner.next (old : Winner W w B t a s) (h : Inputs W p q w B t s)
    (cand : Candidate W w c s) (fr : SameOutside updateWrites s y)
    (regs : Registers B t (advance B t a c) y) : Winner W w B t (advance B t a c) y := by
  refine ⟨regs, fun x e => ?_⟩
  rcases advance_source B t a c with prev | new
  · obtain ⟨loc, bound⟩ := old.valid x (prev.symm.trans e)
    exact ⟨loc.keep (fr.mono sub_client), bound⟩
  · obtain ⟨_, loc, fit⟩ := cand.payload x (new.symm.trans e)
    exact ⟨loc.keep (fr.mono sub_client), score_bits h.hx h.hv fit⟩

#print axioms readWinner
#print axioms Inputs.room
#print axioms Candidate.empty
#print axioms Candidate.present
#print axioms Winner.empty
#print axioms Winner.present
#print axioms Winner.read
#print axioms Winner.scaled
#print axioms mem_clientWrites
#print axioms client_space
#print axioms sub_client
#print axioms high_frame
#print axioms Inputs.keep
#print axioms Located.keep
#print axioms Winner.keep
#print axioms Candidate.keep
#print axioms Winner.control
#print axioms Inputs.scalar
#print axioms advance_source
#print axioms Winner.next

end CVPRelease.ScoreFold
