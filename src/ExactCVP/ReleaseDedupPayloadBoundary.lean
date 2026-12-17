import ExactCVP.ReleaseDedupPayloadAutoPlaced

/-! # Degenerate dimensions and constant classes on the full program -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Twice (Pair keepRows Cleared)

variable {u n : ℕ} {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h : Fin n → ℤ}
  {g : Pair n → Fin m → ℤ}

theorem empty_run (lay : Layout W B src dst 0 m) (args : AutoArgs s B src dst 0 m)
    (hw : DistinctRows.width 0 m 0 ≤ W.width) :
    Runs W autoDedup s (83 + 27*m) (autoWrites B dst 0 m 0)
      (fun z => z 213 = 0 ∧ z 22 = 0 ∧ Materialized z B.dest ([] : List (Fin m → ℤ)) ∧
        Materialized z dst ([] : List (Fin 2 → ℤ)) ∧ ∀ a, 256 < a → z a = s a) := by
  have path := auto_from_memory lay args (by rw [dataWidth_empty]; exact hw)
    (by intro j hj; omega)
  dsimp only at path
  rw [dataWidth_empty, autoTicks_formula] at path
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.zero_mul] at path
  apply path.result
  intro z fr res
  have save := preserved lay le_rfl fr
  refine ⟨res.input.args.rows.pack.exponent, res.count, res.rows, res.pairs, ?_⟩
  intro a ha
  exact save.caller a ha (by simp [workspace]) (by simp) (by simp)

/-- With only one row class the physical source is the last position.
Both tails stay unchanged even when the payload differs at every row. -/
theorem constant_run {X : IntTable (r+1) m} {Y : IntTable (r+1) 2}
    (lay : Layout W B src dst (r+1) m) (input : AutoInput B src dst X Y s)
    (hw : DistinctRows.width (r+1) m (dataWidth X) ≤ W.width)
    (wide : FitsTable (W.env 0).width Y) (same : ∀ i, X i = X (Fin.last r)) :
    Runs W autoDedup s (autoTicksFor (r+1) m (dataWidth X) 1) (autoWrites B dst (r+1) m 1)
      (fun z => z 213 = (dataWidth X : ℤ) ∧ z 22 = 1 ∧ z B.ids = (r : ℤ) ∧
        Materialized z B.dest [X (Fin.last r)] ∧ Materialized z dst [Y (Fin.last r)] ∧
        z dst = s (src+r*2) ∧ z (dst+1) = s (src+r*2+1) ∧
        Preserved B src dst (r+1) m 1 s z) := by
  have eq : chosen (dataWidth X) X = [Fin.last r] :=
    StableLast.lastIDs_constant (fun i =>
      (PackRows.keys_eq_iff (dataWidth_fits X) i _).mpr (same i))
  have path := auto_run_precise lay input hw wide
  dsimp only at path
  rw [eq] at path
  apply path.result
  intro z fr res
  have rows := res.rows
  have pairs := res.pairs
  have pos := res.positions
  rw [eq, List.map_singleton] at rows pairs pos
  have read := pairs.table ⟨0, by simp⟩
  exact ⟨res.input.args.rows.pack.exponent, rows.count, pos ⟨0, by simp⟩,
    rows, pairs,
    (read 0).trans (input.pairs (Fin.last r) 0).symm,
    (read 1).trans (input.pairs (Fin.last r) 1).symm, preserved lay (by omega) fr⟩

/-- No coordinate load can occur at width zero in the row dimension,
but the two ID words are still read from the final input record. -/
theorem zero_dim_run {ids : Pairs (r+1) u} (lay : Layout W B src dst (r+1) 0)
    (args : AutoArgs s B src dst (r+1) 0) (data : IdsAt s src ids)
    (hw : DistinctRows.width (r+1) 0 0 ≤ W.width) (hu : u.size ≤ (W.env 0).width) :
    Runs W autoDedup s (autoTicksFor (r+1) 0 0 1) (autoWrites B dst (r+1) 0 1)
      (fun z => z 213 = 0 ∧ z 22 = 1 ∧ z B.ids = (r : ℤ) ∧
        z dst = ((ids (Fin.last r)).1.val : ℤ) ∧ z (dst+1) = ((ids (Fin.last r)).2.val : ℤ) ∧
        ∀ j, 2 ≤ j → j < (r+1)*2 → z (dst+j) = s (dst+j)) := by
  let X : IntTable (r+1) 0 := fun _ j => Fin.elim0 j
  have path := constant_run lay (X := X) ⟨args, fun _ j => Fin.elim0 j, ids_table.mp data⟩
    (by rw [dataWidth_zero_dim]; exact hw) (ids_fit ids hu) (fun _ => funext fun j => Fin.elim0 j)
  rw [dataWidth_zero_dim] at path
  apply path.result
  rintro z _ ⟨width, count, pos, _, _, left, right, frame⟩
  exact ⟨width, count, pos, left.trans (data (Fin.last r)).1, right.trans (data (Fin.last r)).2,
    frame.pairTail⟩

theorem zero_width_run {X : IntTable (r+1) m} {Y : IntTable (r+1) 2}
    (lay : Layout W B src dst (r+1) m) (input : AutoInput B src dst X Y s)
    (zero : FitsTable 0 X) (hw : DistinctRows.width (r+1) m 0 ≤ W.width)
    (wide : FitsTable (W.env 0).width Y) :
    Runs W autoDedup s (autoTicksFor (r+1) m 0 1) (autoWrites B dst (r+1) m 1)
      (fun z => z 213 = 0 ∧ z 22 = 1 ∧ z B.ids = (r : ℤ) ∧
        Materialized z B.dest [fun _ : Fin m => (0 : ℤ)] ∧
        Materialized z dst [Y (Fin.last r)]) := by
  have width := Nat.eq_zero_of_le_zero (dataWidth_le_iff.mpr zero)
  have eq (i : Fin (r+1)) : X i = fun _ => (0 : ℤ) := by
    funext j
    have h := PackRows.fits_iff.mp (zero i j)
    rw [pow_zero, abs_lt] at h
    omega
  have path := constant_run lay input (by rw [width]; exact hw) wide
    (fun i => (eq i).trans (eq _).symm)
  rw [width] at path
  apply path.result
  rintro z _ ⟨out, count, pos, rows, pairs, _⟩
  rw [eq] at rows
  exact ⟨out, count, pos, rows, pairs⟩

/-- All seven arrays can start at the exclusive upper limit when empty. -/
theorem empty_at_limit (args : AutoArgs s (DistinctRows.adjacent 258 0 0) 258 258 0 0) :
    Runs (window 258 0 0 0) autoDedup s 83
      (autoWrites (DistinctRows.adjacent 258 0 0) 258 0 0 0)
      (fun z => z 213 = 0 ∧ z 22 = 0 ∧ Materialized z 258 ([] : List (Fin 0 → ℤ)) ∧
        Materialized z 258 ([] : List (Fin 2 → ℤ)) ∧ ∀ a, 256 < a → z a = s a) :=
  empty_run (adjacent_layout (W := window 258 0 0 0) (base := 258) (r := 0) (m := 0)
    (by decide) (by decide)) args le_rfl

#print axioms empty_run
#print axioms empty_at_limit
#print axioms constant_run
#print axioms zero_dim_run
#print axioms zero_width_run

end CVPRelease.DedupPayload

