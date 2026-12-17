import ExactCVP.ReleaseListHeadersMoves

/-! # Reusing the direct scoring arrays from the canonical grid checkpoint -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff)
open CanonRows (nextFree score target)
open Edge (TableAt RowAt)
open ScoreRAM (clearedX clearedV)
open GramScale (columns rhs)
open CVPBase.Distance (denominator)
open Greedy (Tapes replay)
open RSA.RAM.Lib (WordsAt)

variable {m n p f : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {hist : Tapes n}
  {x u y : State} {P : Program} {us : List (Coeff n)} {sch : Schedule}
  {layout : FlagLayout.Bases} {a : Args} {d : View}

/-- The direct wire, scoring tables, and indexed rows are already in
GridInput. The direct branch reads no words from the zero table. -/
theorem grid_data (r : GridInput.Input sch A t hist us layout f x)
    (old : Retained f x.mem u.mem) :
    let p := CanonGate.start A hist layout
    let B := (replay A hist n).basis
    265 ≤ p ∧ WordsAt u.mem p (CVPRelease.Input.fields B t) ∧
    TableAt u.mem (score p m n) (clearedX B t) ∧ RowAt u.mem (target p m n) (clearedV B t) ∧
    TableAt u.mem (nextFree p m n) us.get ∧ nextFree p m n + us.length*n ≤ f := by
  intro p B
  have hi : 265 ≤ p := HotSetup.grid_high r
  have top : nextFree p m n + us.length*n ≤ f := r.room
  have endp := top
  unfold nextFree CanonRows.zeros target at endp
  have low : p ≤ score p m n := Nat.le_add_right ..
  have data := r.matrix
  have vec := r.target
  rw [r.scorePtrs.matrix, Int.toNat_natCast] at data
  rw [r.scorePtrs.rhs, Int.toNat_natCast] at vec
  refine ⟨hi, ?_, ?_, ?_, old.table (by rw [CanonRows.next_eq]; omega) top r.moves, top⟩
  · intro i
    have bound := i.isLt.trans_eq (CVPRelease.Input.fields_length B t)
    unfold score at endp
    exact (old (p+i.val) (by omega) (by omega)).trans (r.currentWire i)
  · unfold clearedX
    rw [← Twice.inputDen_eq]
    intro i j
    have := Edge.flat_bound i j
    exact (old _ (by omega) (by omega)).trans (data i j)
  · unfold clearedV
    rw [← Twice.inputDen_eq]
    intro i
    unfold target
    exact (old _ (by omega) (by omega)).trans (vec i)

/-- The selected count and basis determine the prefix. The direct branch
does not need a second length word or a nonempty movement table. -/
theorem direct_prefix (out : Delivered .direct m n a d B t t P u y)
    (rows : TableAt u.mem a.moves us.get) (le : a.K ≤ us.length)
    (count : a.K = Moves.repetitions (GridArgs.height B) a.split 4) :
    let selected := ForestInput.prefixOf B (y.mem 165).toNat 4 us
    prefixRows y.mem n = selected ∧ y.mem 184 = (selected.length : ℤ) ∧
      CorrBatch.Rows y.mem (y.mem 183).toNat selected := by
  have h := out.prefix_eq rows le
  rw [out.header.split, Int.toNat_natCast]
  rw [count] at h
  exact h

def directView (B : Basis m n) (t : Fin m → ℚ) (p col : ℕ) : View :=
  ⟨score p m n, target p m n, col, denominator B t⟩

/-- Derive the direct bank from a previous grid state. The column and
cache arguments describe the two canonical objects supplied in 226/227.
GridInput itself also carries a possibly differently scaled replay table. -/
theorem from_grid (r : GridInput.Input sch A t hist us layout f x)
    (old : Retained f x.mem u.mem) (ports : Ports .direct m n a u.mem)
    (wire : a.p = CanonGate.start A hist layout) (move : a.moves = nextFree a.p m n)
    (matrix : u.mem 221 = x.mem 221) (rhsPtr : u.mem 222 = x.mem 222)
    (scale : u.mem 220 = x.mem 220) {col : ℕ} (ptr : u.mem 226 = (col : ℤ))
    (ch : 257 ≤ col) (gh : 257 ≤ a.cache)
    (packed : GramRAM.Packed u.mem col (columns (replay A hist n).basis t)
      (rhs (replay A hist n).basis t))
    (cache : CacheRAM.Materialized a.cache (LevelReuse.prepare (replay A hist n).basis t) u.mem)
    (grid : 0 < a.x ∧ 0 < a.y) (margin : a.b = 0 ∧ a.q = 1)
    (le : a.K ≤ us.length) (high : 265 ≤ a.F) (tail : Guest.Clean a.F u.mem)
    (live : u.halted = false) (site : Guest.Placed P u.pc (code .direct u.pc)) :
    let B := (replay A hist n).basis
    ∃ y, Delivered .direct m n a (directView B t a.p col) B t t P u y ∧
      prefixRows y.mem n = us.take a.K ∧ y.mem 184 = ((us.take a.K).length : ℤ) ∧
      CorrBatch.Rows y.mem (y.mem 183).toNat (us.take a.K) := by
  intro B
  obtain ⟨lo, words, mx, vec, moves, _⟩ := grid_data r old
  rw [← wire] at lo words mx vec moves
  have ms : 257 ≤ score a.p m n := by unfold score; omega
  have mt : 257 ≤ target a.p m n := by unfold target; omega
  have mh : 257 ≤ a.moves := by rw [move, CanonRows.next_eq]; omega
  have reg : u.mem 221 = (a.base : ℤ) := ports.base
  have src : Direct a (directView B t a.p col) u.mem := by
    refine ⟨?_, ?_, ptr, ?_⟩
    · change a.base = score a.p m n
      rw [wire]
      exact Int.natCast_inj.mp (reg.symm.trans (matrix.trans r.scorePtrs.matrix))
    · change u.mem 222 = (target a.p m n : ℤ)
      rw [wire]
      exact rhsPtr.trans r.scorePtrs.rhs
    · change u.mem 220 = (denominator B t : ℤ)
      rw [← Twice.inputDen_eq]
      exact scale.trans r.scale
  have data : Resident a (directView B t a.p col) B t t u.mem :=
    ⟨by omega, ms, mt, ch, gh, words, rfl, mx, vec, packed, cache⟩
  obtain ⟨y, out, _⟩ := direct ports src data mh grid margin high tail live site
  rw [← move] at moves
  exact ⟨y, out, out.prefix_eq moves le⟩

#print axioms grid_data
#print axioms direct_prefix
#print axioms from_grid
end CVPRelease.ListHeaders
