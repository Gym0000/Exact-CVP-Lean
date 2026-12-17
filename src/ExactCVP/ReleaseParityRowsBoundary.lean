import ExactCVP.ReleaseParityRowsNextPC
import ExactCVP.ReleaseParityRowsTime

/-! # Empty rectangles, empty rows and zero-width hash keys -/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open B.HashRAM (work hashTicks)
open Spec (Coeff)
open CVP.Recombination (Draw)
open Pilot.Connecting (boolVec)
open BucketOrder (input)

variable {u n k b p xp Q l r h j out w H : ℕ} {s : Memory}
  {X : IntTable u n} {xs : List (Coeff n)}

/-- Even when the nonzero dimension exceeds the address limit, the
setup reads its size-bounded register and the body is never entered. -/
theorem empty (zero : u*n = 0) (lo : 256 < b) (hi : b ≤ H) (dst : 256 < xp) (top : xp ≤ H)
    (ru : s 100 = (u : ℤ)) (rn : s 101 = (n : ℤ))
    (rb : s 103 = (b : ℤ)) (rx : s 208 = (xp : ℤ)) (X : IntTable u n) :
    ∃ z, ExactRun (window H u n 0) parityText s z 6 (work 25) ∧
      Result b xp X s z ∧ (∀ a, 256 < a → z a = s a) ∧
      accessLog b xp X = [none, none, none, none, none, none] := by
  have lyt : Layout (window H u n 0) b xp u n := by
    refine ⟨⟨lo, ?_⟩, ⟨dst, ?_⟩, ?_⟩
    · simpa [zero, window] using hi
    · simpa [zero, window] using top
    · simp [zero]
  have absurdIndex (i : Fin u) (t : Fin n) : False := by
    have := Edge.flat_bound i t
    omega
  have d : Entry b xp X s := ⟨ru, rn, rb, rx, fun i t => (absurdIndex i t).elim⟩
  have fit : FitsTable 0 X := fun i t => (absurdIndex i t).elim
  obtain ⟨z, path, res⟩ := parity_exact lyt d fit (window_wide ..)
  rw [rate, zero, Nat.mul_zero, Nat.add_zero, writes, zero, rg_zero, Finset.union_empty] at path
  refine ⟨z, path, res, fun a ha => path.frame a (by rw [B.HashRAM.in_work]; omega), ?_⟩
  have noLoop {d : ℕ} (f : Fin d → Edge.Log) (e : d = 0) :
      Edge.loopLog f d le_rfl = [none, none, none] := by subst d; rfl
  rw [accessLog, noLoop _ zero]
  rfl

theorem no_rows {φ : Draw k n} (d : DrawEntry b p Q l r h j out φ [] s)
    (lo : 258 ≤ b) (sep : b ≤ p) (hx : rowsBase p k n ≤ l) (hl : l ≤ r)
    (hr : r ≤ H) (keys : 2^k ≤ H) :
    ∃ z, ExactRun (window H 0 n 0) clientText s z 13 (work 46) ∧
      Keyed b p Q l r h j out φ [] z ∧ ∀ a, 256 < a → z a = s a := by
  have fit : FitsTable 0 ([] : List (Coeff n)).get := fun i => Fin.elim0 i
  obtain ⟨z, path, done⟩ := client_exact (W := window H 0 n 0) d lo
    (by simpa using sep) (by simpa using hx) hl hr keys fit (window_wide ..)
  have scope : clientWrites (rowsBase p k n) l r 0 n = work 46 := by
    ext a
    rw [mem_clientWrites, B.HashRAM.in_work, Nat.zero_mul]
    omega
  simp only [List.length_nil, client_rate, Nat.zero_mul, Nat.add_zero, scope] at path
  exact ⟨z, path, done, fun a ha => path.frame a (by rw [B.HashRAM.in_work]; omega)⟩

theorem zero_width {φ : Draw 0 n} (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : p+xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ H) (fit : FitsTable w xs.get) :
    ∃ z, ExactRun (window H xs.length n w) clientText s z
        (13 + xs.length*(10*n+18)) (clientWrites p l r xs.length n) ∧
      Keyed b p Q l r h j out φ xs z ∧
      ∀ i : Fin xs.length, z (l+i.val) = 0 ∧ z (r+i.val) = 0 := by
  have eq : rowsBase p 0 n = p := by simp [rowsBase, offsetBase]
  have cap : 2^0 ≤ H := by omega
  obtain ⟨z, path, done⟩ := client_exact (W := window H xs.length n w) d lo sep
    (by rwa [eq]) hl hr cap fit (window_wide ..)
  simp only [client_rate, Nat.zero_mul, Nat.add_zero, eq] at path
  refine ⟨z, path, done, ?_⟩
  intro i
  rw [(done.keys []).left i, (done.keys []).right i]
  simp [R.Input.f, R.Input.g, B.hash, B.mask, B.pack]

theorem pack_false (k : ℕ) : B.pack (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, BucketOrder.pack_cons, ih]; simp

/-- When n is zero, each record still hashes. Its keys are zero and the
packed offset, even with more buckets than records. -/
theorem no_columns {φ : Draw k 0} {ys : List (Coeff 0)}
    (d : DrawEntry b p Q l r h j out φ ys s)
    (lo : 258 ≤ b) (sep : b ≤ p) (hx : p+k ≤ l)
    (hl : l+ys.length ≤ r) (hr : r+ys.length ≤ H) (keys : 2^k ≤ H) :
    ∃ z, ExactRun (window H ys.length 0 0) clientText s z
        (13 + ys.length*(k*22+18)) (clientWrites (p+k) l r ys.length 0) ∧
      Keyed b p Q l r h j out φ ys z ∧
      ∀ i : Fin ys.length, z (l+i.val) = 0 ∧ z (r+i.val) = (B.mask (boolVec φ.2) : ℤ) := by
  have fit : FitsTable 0 ys.get := fun _ t => Fin.elim0 t
  obtain ⟨z, path, done⟩ := client_exact (W := window H ys.length 0 0) d lo
    (by simpa using sep) (by simpa [rowsBase, offsetBase] using hx)
    hl hr keys fit (window_wide ..)
  simp only [client_rate, rowsBase, offsetBase, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at path
  refine ⟨z, path, done, ?_⟩
  intro i
  have hf : (input φ ys []).f i = 0 := by
    simp [R.Input.f, B.hash, B.dot, List.ofFn_const, pack_false]
  rw [(done.keys []).left i, (done.keys []).right i, R.Input.g, hf, Nat.zero_xor]
  exact ⟨rfl, rfl⟩

#print axioms empty
#print axioms no_rows
#print axioms zero_width
#print axioms no_columns

end CVPRelease.ParityRows
