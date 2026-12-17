import ExactCVP.ReleaseColumnRAMEntry

/-!
# The protected input and consumers of the signed blocks

Protection is stated for every memory satisfying the frame, so it applies
at intermediate times as well as on return. Only the trailing clean bank
moves. The old frontier remains available in its original register.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open SafeStart (free initialWidth)
variable {m n p q : ℕ} {v u : Memory} {B : Basis m n} {t : Fin m → ℚ} {c : Schedule}

structure Protected (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (v u : Memory) : Prop where
  bank : ∀ i, 200 ≤ i → i ≤ 209 → u i = v i
  input : SafeStart.Prepared c B t u
  branch : Branch.Result c n u
  matrix : u 208 = ↑(SafeStart.a (cvpBits B t).length + 2)
  target : u 209 = ↑(SafeStart.a (cvpBits B t).length + 2 + 2*(m*n))
  clean : Guest.Clean (frontier (cvpBits B t).length m n) u

theorem Entry.protected (entry : Entry c B t v)
    (fr : SameOutside (writes (free (cvpBits B t).length m n) (m*n+m)) v u) :
    Protected c B t v u := by
  have hp := free_high (cvpBits B t).length m n
  have bank (i : ℕ) (a : 200 ≤ i) (b : i ≤ 209) : u i = v i :=
    fr i (by rw [mem_writes]; omega)
  have low := (SafeStart.beyond (cvpBits B t).length).1
  have r := entry.ready
  refine ⟨bank, ⟨⟨(bank 200 le_rfl (by decide)).trans r.rank,
    (bank 201 (by decide) (by decide)).trans r.divisor,
    (bank 202 (by decide) (by decide)).trans r.savings,
    (bank 203 (by decide) (by decide)).trans r.base,
    (bank 204 (by decide) (by decide)).trans r.rows,
    (bank 205 (by decide) (by decide)).trans r.length,
    (bank 206 (by decide) (by decide)).trans r.firstFree,
    (bank 207 (by decide) (by decide)).trans r.count⟩, ?_⟩,
    ⟨(fr 30 (by rw [mem_writes]; omega)).trans r.branch.flag,
      fun pos => (r.branch.positive pos).frame fr ?_⟩,
    (bank 208 (by decide) (by decide)).trans entry.pointers.matrix,
    (bank 209 (by decide) le_rfl).trans entry.pointers.target, ?_⟩
  · intro i
    have bound := i.isLt.trans_eq (Input.fields_length B t)
    apply Eq.trans _ (r.table i)
    apply fr
    rw [mem_writes, free, SafeStart.F₀]
    omega
  · intro i a b
    rw [mem_writes]
    omega
  · intro a ha
    unfold frontier at ha
    exact (fr _ (by rw [mem_writes]; omega)).trans (r.clean a (by omega))

theorem Protected.fields (h : Protected c B t v u) :
    WordsAt u (u 203).toNat (Input.fields B t) ∧
    WordsAt u (u 208).toNat ((Input.fields B t).drop 2) := by
  rw [h.input.base, h.matrix, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨h.input.table, DenomRAM.parsed_tail h.input.table⟩

/-- For the additional tagged tape, use exactly the shape condition of
SafeStart.Finished.saved. The high field table needs no such condition. -/
theorem saved_tape (shape : 0 < m ∨ n = 0)
    (saved : CVPBase.RAM.Relocate.Saved (cvpBits B t) v)
    (fr : SameOutside (writes (free (cvpBits B t).length m n) (m*n+m)) v u) :
    CVPBase.RAM.Relocate.Saved (cvpBits B t) u := by
  have len := SafeStart.tape_length B t shape
  let L := (cvpBits B t).length
  have keep (a : ℕ) (lo : CVPBase.RAM.Relocate.base L - 1 ≤ a)
      (hi : a < CVPBase.RAM.Relocate.base L + L) : u a = v a := by
    apply fr
    rw [mem_writes, free_eq, SafeStart.a]
    change L = 4 ∨ 10 ≤ L at len
    unfold CVPBase.RAM.Relocate.base at lo hi
    dsimp only [L] at lo hi len
    omega
  refine ⟨(keep _ le_rfl ?_).trans saved.header, fun i => (keep _ ?_ ?_).trans (saved.tag i)⟩
  all_goals dsimp only [L]; omega

/-- Denominator and scoring block are outside the entire transpose frame. -/
theorem prepared_keep (h : DenomRAM.Prepared B t p v) (hp : 257 < p)
    (fr : SameOutside (transposeWrites (p+(m*n+m)) (m*n+m)) v u) :
    DenomRAM.Prepared B t p u := by
  have acc := fr 220 (by rw [mem_transpose]; omega)
  have keep (a : ℕ) (ha : p ≤ a) (hb : a < p+(m*n+m)) : u a = v a :=
    fr a (by rw [mem_transpose]; omega)
  refine ⟨acc.trans h.common, acc.trans h.exactDen, by rw [acc]; exact h.positive, ?_, ?_, ?_,
    h.left_zero, h.right_zero, by rw [acc]; exact h.width.1, ?_⟩
  · intro t₁ t₂ i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega) (by omega)).trans (h.matrix t₁ t₂ i j)
  · exact fun i => (keep _ (by omega) (by omega)).trans (h.left i)
  · exact fun i => (keep _ (by omega) (by omega)).trans (h.right i)
  · intro i
    rw [keep _ (by omega) (by omega)]
    exact h.width.2 i

def rowData (B : Basis m n) (t : Fin m → ℚ) : Split.IntTable m n :=
  fun i j => GramScale.columns B t j i

theorem prepared_fit (h : DenomRAM.Prepared B t p v) :
    Edge.FitsTable (cvpBits B t).length (rowData B t) ∧
    Edge.Fits (cvpBits B t).length (GramScale.rhs B t) := by
  constructor
  · intro i j
    have e : v (p+i.val*n+j.val) = rowData B t i j := h.matrix t 0 i j
    rw [← e, Nat.add_assoc]
    exact h.width.2 (Fin.castAdd m (DenomRAM.offset i j))
  · intro i
    have e : v (p+m*n+i.val) = GramScale.rhs B t i := h.left i
    rw [← e, Nat.add_assoc]
    exact h.width.2 (Fin.natAdd (m*n) i)

/-- Full postcondition with direct handoffs to scoring and Gram computation. -/
structure Result (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (v : Memory)
    (p q : ℕ) (u : Memory) : Prop where
  dst : p = (v 206).toNat
  adjacent : q = p+(m*n+m)
  protectedInput : Protected c B t v u
  descriptors : DenomRAM.Args (v 208).toNat p (m*n+m) u
  savedWidth : u 219 = v 210
  selected : u 219 = ↑(initialWidth c n)
  prepared : DenomRAM.Prepared B t p u
  pointers : Pointers p q m n u
  columns : Edge.TableAt u q (GramScale.columns B t)
  rhs : Edge.RowAt u (q+n*m) (GramScale.rhs B t)
  clean : Guest.Clean (q+(m*n+m)) u

namespace Result

variable (h : Result c B t v p q u)
include h

theorem physical :
    DenomRAM.Prepared B t (u 212).toNat u ∧
    Edge.TableAt u (u 215).toNat (GramScale.columns B t) ∧
    Edge.RowAt u (u 216).toNat (GramScale.rhs B t) ∧
    Guest.Clean (u 217).toNat u ∧ u 219 = ↑(initialWidth c n) := by
  rw [h.descriptors.dest, h.pointers.columns, h.pointers.target, h.pointers.next,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨h.prepared, h.columns, h.rhs, h.clean, h.selected⟩

theorem widths :
    bits (u 220) ≤ (cvpBits B t).length ∧
    (∀ i : Fin (m*n+m), bits (u (p+i.val)) ≤ (cvpBits B t).length) ∧
    (∀ i : Fin (n*m+m), bits (u (q+i.val)) ≤ (cvpBits B t).length) := by
  obtain ⟨matrix, target⟩ := prepared_fit h.prepared
  refine ⟨h.prepared.width.1, h.prepared.width.2, ?_⟩
  intro i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · change bits (u (q+k.val)) ≤ _
    rw [Edge.tableAt_iff_flat.mp h.columns k]
    exact matrix k.modNat k.divNat
  · change bits (u (q+(n*m+j.val))) ≤ _
    rw [← Nat.add_assoc, h.rhs j]
    exact target j

end Result

#print axioms rowData
#print axioms Entry.protected
#print axioms prepared_keep
#print axioms Result.widths
end CVPRelease.ColumnRAM
