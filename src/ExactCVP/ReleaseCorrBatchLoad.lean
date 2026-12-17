import ExactCVP.ReleaseCorrBatchCopy

/-! # Dense tables, batch initialization and consumption of one root -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt)

variable {W : Window} {p q n a k : ℕ} {u v : Memory} {x : Fin n → ℤ}
    {xs ys : List (Fin n → ℤ)}

/-- Direct row-major representation, retaining order, signs and multiplicities. -/
def Rows (u : Memory) (p : ℕ) (xs : List (Fin n → ℤ)) : Prop :=
  ∀ i x, xs[i]? = some x → RowAt u (p+i*n) x

theorem Rows.nil (u : Memory) (p : ℕ) : Rows (n := n) u p [] := by
  intro i x h
  simp at h

theorem rows_cons : Rows u p (x::xs) ↔ RowAt u p x ∧ Rows u (p+n) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 x rfl, fun i r hi => ?_⟩
    rw [show p+n+i*n = p+(i+1)*n by rw [Nat.succ_mul]; omega]
    exact h (i+1) r hi
  · rintro ⟨h, t⟩ (_ | i) r hr
    · obtain rfl := Option.some.inj hr
      simpa using h
    · rw [show p+(i+1)*n = p+n+i*n by rw [Nat.succ_mul]; omega]
      exact t i r hr

theorem Rows.keep (h : Rows u p xs)
    (fr : ∀ i, p ≤ i → i < p+xs.length*n → v i = u i) : Rows v p xs := by
  intro i x hi j
  have bound := Nat.mul_le_mul_right n (show i+1 ≤ xs.length from
    (List.getElem?_eq_some_iff.mp hi).choose)
  rw [Nat.succ_mul] at bound
  exact (fr _ (by omega) (by omega)).trans (h i x hi j)

theorem Rows.join (h : Rows u p xs) (tail : Rows u (p+xs.length*n) ys) :
    Rows u p (xs ++ ys) := by
  intro i x hi
  by_cases small : i < xs.length
  · rw [List.getElem?_append_left small] at hi
    exact h i x hi
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [show p+i*n = p+xs.length*n+(i-xs.length)*n by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]]
    exact tail _ x hi

/-- The three arguments are never used as scratch. -/
structure Args (p k q : ℕ) (u : Memory) : Prop where
  input : u 100 = ↑p
  length : u 101 = ↑k
  output : u 102 = ↑q

structure Cursors (p k q a : ℕ) (u : Memory) : Prop where
  one : u 103 = 1
  left : u 104 = ↑k
  source : u 105 = ↑p
  dest : u 106 = ↑q
  count : u 107 = ↑a

theorem Cursors.keep (h : Cursors p k q a u)
    (fr : ∀ i, 103 ≤ i → i ≤ 107 → v i = u i) : Cursors p k q a v := by
  constructor <;> rw [fr _ (by decide) (by decide)]
  · exact h.one
  · exact h.left
  · exact h.source
  · exact h.dest
  · exact h.count

/-- In dimension zero k is independent of the memory extent, so it gets
its own bit bound, also used for the number of successes. -/
theorem init_runs (args : Args p k q u) (room : 256 < W.hi)
    (hp : p ≤ W.hi) (hq : q ≤ W.hi) (hk : k.size ≤ W.width) :
    Runs W initText u 5 initSet (Cursors p k q 0) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word hp
  have wq : addressBits q ≤ (W.env 0).width := address_word hq
  have wk : addressBits k ≤ (W.env 0).width := data_word (z := ↑k) hk
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W initOps u := by
    simp [initOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, args.input, args.length, args.output,
      wp, wq, wk, one, zero]
    omega
  have wr : writesIn initSet initOps u := by
    simp [initOps, writesIn, lower, Op.writeAddress, initSet]
  refine Runs.block initOps safe wr ?_
  constructor <;> simp [initOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    args.input, args.length, args.output]

theorem consume_runs (c : Cursors p (k+1) q a u) (dim : u 19 = ↑n)
    (room : 256 < W.hi) (hp : p+n ≤ W.hi) (hk : (k+1).size ≤ W.width) :
    Runs W (block consumeOps) u 2 (rg 104 2) (Cursors (p+n) k q a) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have wk : bits ((k : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact data_word hk
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W consumeOps u := by
    simp [consumeOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c.source, c.one, c.left, dim, wp, wn, wk, one]
    omega
  have wr : writesIn (rg 104 2) consumeOps u := by
    simp [consumeOps, writesIn, lower, Op.writeAddress]
  refine Runs.block consumeOps safe wr ?_
  constructor <;> simp [consumeOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    dim, c.one, c.left, c.source, c.dest, c.count]

/-- Read exactly one input row into the existing point and advance only
the input cursor and remaining count. -/
theorem load_runs {cp : ℕ} (c : Cursors p (k+1) q a u)
    (dim : u 19 = ↑n) (point : u 24 = ↑cp)
    (lo : 258 ≤ p) (sep : p+n ≤ cp) (hi : cp+n ≤ W.hi)
    (hk : (k+1).size ≤ W.width) (row : RowAt u p x) (fit : ∀ i, bits (x i) ≤ W.width) :
    Runs W loadText u (loadTicks n) (loadSet cp n)
      (fun v => Cursors (p+n) k q a v ∧ RowAt v cp x) := by
  have lay : CopyLayout W ⟨105, by decide⟩ ⟨24, by decide⟩ p cp n :=
    ⟨by decide, by decide, lo, by omega, by omega, hi, .inl sep⟩
  refine (copy_runs lay ⟨c.one, c.source, point, row⟩ dim fit).seq
    (j := 2) (F := rg 104 2) ?_
  intro v fr copied
  have cv := c.keep (v := v) (fun i _ _ => fr i (by rw [mem_copySet]; omega))
  have dn := (fr 19 (by rw [mem_copySet]; omega)).trans dim
  refine (consume_runs cv dn (W := W) (by omega) (by omega) hk).result ?_
  exact fun _ g next => ⟨next, fun i => (g _ (by rw [mem_rg]; omega)).trans (copied i)⟩

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.init_runs
#print axioms CVPRelease.CorrBatch.load_runs
