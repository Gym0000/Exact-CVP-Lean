import ExactCVP.ReleaseGroupsRead

/-! Compute and store a triple. The local write footprint distinguishes the
one record being updated from both the closed prefix and the unallocated tail. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

structure Selected (n a c : ℕ) (s : Memory) : Prop where
  count : s 22 = ((n+1 : ℕ) : ℤ)
  start : s 28 = (a : ℤ)
  key : s 25 = (c : ℤ)
  zero : s 27 = 0

structure Prepared (p : ℕ) (d : Desc) (s : Memory) : Prop where
  ptr : s 24 = (p : ℤ)
  fetched : s 25 = (d.key : ℤ)
  key : s 26 = (d.key : ℤ)
  stride : s 27 = 3
  start : s 28 = (d.start : ℤ)
  len : s 29 = (d.len : ℤ)
  seen : s 30 = 1

/-- Complete contents of the seven work registers after the final store. -/
structure LastRecord (p : ℕ) (d : Desc) (s : Memory) : Prop where
  ptr : s 24 = ((p+2 : ℕ) : ℤ)
  fetched : s 25 = (d.key : ℤ)
  key : s 26 = (d.key : ℤ)
  stride : s 27 = 3
  start : s 28 = (d.start : ℤ)
  len : s 29 = (d.len : ℤ)
  seen : s 30 = 1

theorem LastRecord.move {p : ℕ} (h : LastRecord p d m) (fr : SameOutside Radix.motion m v) :
    LastRecord p d v := by
  have eq (i : ℕ) (lo : 24 ≤ i) (hi : i ≤ 30) : v i = m i :=
    fr _ (by
      simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
      omega)
  exact ⟨(eq _ (by decide) (by decide)).trans h.ptr,
    (eq _ (by decide) (by decide)).trans h.fetched, (eq _ (by decide) (by decide)).trans h.key,
    (eq _ (by decide) (by decide)).trans h.stride, (eq _ (by decide) (by decide)).trans h.start,
    (eq _ (by decide) (by decide)).trans h.len, (eq _ (by decide) (by decide)).trans h.seen⟩

theorem prepare_run (room : 256 < w.hi) (space : out+3*u ≤ w.hi)
    (hk : k < u) (hn : n ≤ k) (ha : a ≤ k) (wc : c.size ≤ (w.env 0).width)
    (ptr : m 207 = (out : ℤ)) (pos : Position k j m) (sel : Selected n a c m) :
    Runs w (block prepare) m 8 (rg 24 7)
      (Prepared (out+3*n) ⟨c,a,k+1-a⟩) := by
  have word : addressBits c ≤ (w.env 0).width := wc
  have w0 : bits (0 : ℤ) = 0 := rfl
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w3 : bits (3 : ℤ) ≤ (w.env 0).width := address_word (i := 3) (by omega)
  have wn : addressBits n ≤ (w.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wn' : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := n+1) (by omega)
  have wk' : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := k+1) (by omega)
  have wt : bits ((n : ℤ)*3) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := n*3) (by omega)
  apply Runs.block
  · simp [prepare, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, sel.key, sel.zero, sel.count, sel.start, pos.idx, pos.unit,
      ptr, word, w0, w1, w3, wn, wa, wk, wo, wn', wk', wt]
    omega
  · simp [prepare, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;>
      simp [prepare, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, sel.key, sel.zero,
        sel.count, sel.start, pos.idx, pos.unit, ptr, Int.natCast_sub (show a ≤ k+1 by omega),
        mul_comm (n : ℤ) 3]

variable {p : ℕ}

theorem emit_run (high : 256 < p) (room : p+3 ≤ w.hi) (wc : d.key.size ≤ (w.env 0).width)
    (ha : d.start ≤ w.hi) (hl : d.len ≤ w.hi) (unit : m 23 = 1) (h : Prepared p d m) :
    Runs w (block emit) m 5 (insert 24 (rg p 3))
      (fun s => Triple s p d ∧ s 24 = ((p+2 : ℕ) : ℤ)) := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wo : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wa : addressBits d.start ≤ (w.env 0).width := address_word ha
  have wl : addressBits d.len ≤ (w.env 0).width := address_word hl
  have word : addressBits d.key ≤ (w.env 0).width := wc
  have wp : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := p+1) (by omega)
  have wq : bits ((p : ℤ)+1+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := p+1+1) (by omega)
  have ptr1 : ((p : ℤ)+1).toNat = p+1 := by omega
  have ptr2 : ((p : ℤ)+1+1).toNat = p+2 := by omega
  have ne (i : ℕ) (hi : i ≤ 256) : i ≠ p := by omega
  have ne' (i : ℕ) (hi : i ≤ 256) : i ≠ p+1 := by omega
  have ne2 : 24 ≠ p+2 := by omega
  have diff : p ≠ 24 := by omega
  have diff' : p+1 ≠ 24 := by omega
  apply Runs.block
  · simp [emit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, h.ptr, h.key, h.start, h.len, unit, ne, ne', ptr1,
      ptr2, word, wa, wl, w1, wo, wp, wq]
    omega
  · simp [emit, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      h.ptr, unit, ne, ne', ptr1, ptr2]
  · simp [emit, Triple, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.ptr,
      h.key, h.start, h.len, unit, ne, ne', ne2, ptr1, ptr2, diff, diff']
    omega

def touch (p : ℕ) : Finset ℕ := rg 24 7 ∪ rg p 3

theorem touch_sub : touch (out+3*n) ⊆ writes out (n+1) := by
  intro i hi
  simp only [touch, Finset.mem_union, mem_rg] at hi
  rw [mem_writes]
  omega

theorem touch_small : touch p ⊆ regs ∪ rg p 3 := by
  intro i hi
  simp only [touch, Finset.mem_union, mem_rg, mem_regs] at *
  omega

theorem Position.keep (pos : Position k j m) {E : Finset ℕ}
    (fr : SameOutside E m v) (avoid : ∀ i, i = 20 ∨ i = 21 ∨ i = 23 → i ∉ E) :
    Position k j v :=
  ⟨(fr _ (avoid _ (by decide))).trans pos.idx, (fr _ (avoid _ (by decide))).trans pos.rem,
    (fr _ (avoid _ (by decide))).trans pos.unit⟩

theorem record_run (lay : Layout w src dst out f) (hk : k < u) (hn : n ≤ k)
    (ha : a ≤ k) (wc : c.size ≤ (w.env 0).width) (ptr : m 207 = (out : ℤ))
    (pos : Position k j m) (sel : Selected n a c m) :
    Runs w record m 13 (touch (out+3*n))
      (fun s => Triple s (out+3*n) ⟨c,a,k+1-a⟩ ∧ LastRecord (out+3*n) ⟨c,a,k+1-a⟩ s) := by
  have low := lay.tableHigh
  have high := lay.tableEnd
  have first := prepare_run lay.room high hk hn ha wc ptr pos sel
  refine (first.mono (F := touch (out+3*n)) Finset.subset_union_left le_rfl
    (next := fun s => Prepared (out+3*n) ⟨c,a,k+1-a⟩ s ∧ s 23 = 1)
    (fun _ fr h => ⟨h, (fr _ (by simp)).trans pos.unit⟩)).seq_same (j := 5) ?_
  rintro s _ ⟨ready, unit⟩
  have put := emit_run (by omega) (by omega) wc (by dsimp; omega) (by dsimp; omega) unit ready
  refine put.mono ?_ le_rfl ?_
  · simp [touch, Finset.insert_subset_iff]
  · intro z fr hz
    have eq (i : ℕ) (lo : 25 ≤ i) (hi : i ≤ 30) : z i = s i :=
      fr _ (by simp only [Finset.mem_insert, mem_rg]; omega)
    exact ⟨hz.1, hz.2, (eq _ (by decide) (by decide)).trans ready.fetched,
      (eq _ (by decide) (by decide)).trans ready.key,
      (eq _ (by decide) (by decide)).trans ready.stride,
      (eq _ (by decide) (by decide)).trans ready.start,
      (eq _ (by decide) (by decide)).trans ready.len,
      (eq _ (by decide) (by decide)).trans ready.seen⟩

end CVPRelease.Groups
