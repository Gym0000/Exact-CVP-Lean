import ExactCVP.ReleaseVerifyBlockArithmetic

/-! # Exact traces for the quotient pipeline and cyclic address calculations -/

namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access blockLog indirect)

/-- The same instruction count indexes the exact run and the list of
indirect-access events in every embedding of the fragment. -/
structure Checked (W : Window) (t : Text) (m u : Memory) (E : Finset ℕ) (l : Edge.Log) : Prop where
  path : Edge.ExactRun W t m u l.length E
  access : Edge.Observed t m l

namespace Checked

variable {W : Window} {a b : Text} {m u z : Memory} {E F : Finset ℕ} {l r : Edge.Log}

theorem seq (one : Checked W a m u E l) (two : Checked W b u z E r) :
    Checked W (.seq a b) m z E (l ++ r) :=
  ⟨by rw [List.length_append]; exact one.path.seq two.path,
    one.access.seq one.path rfl two.access⟩

theorem mono (h : Checked W a m u E l) (sub : E ⊆ F) : Checked W a m u F l :=
  ⟨h.path.enlarge sub, h.access⟩

theorem ops (os : Ops) (safe : safeBlock W os m) (dest : writesIn E os m)
    (det : ∀ op ∈ os, ∀ d, op.lower bank 0 ≠ .fairBit d)
    (events : blockLog os m = l) (len : l.length = os.length) :
    Checked W (block os) m (evalBlock os m) E l :=
  ⟨by rw [len]; exact Edge.ExactRun.ofBlock os safe dest, Edge.Observed.ops os det events⟩

end Checked

variable {N base v : ℕ} {W : Window} {m u : Memory} {p : Coord N}

structure Digits (m : Memory) (p : Coord N) : Prop where
  i : m 251 = (p.1.val : ℤ)
  j : m 252 = (p.2.1.val : ℤ)
  k : m 253 = (p.2.2.val : ℤ)

structure Bases (m : Memory) (base N : ℕ) : Prop where
  dim : m 210 = (N : ℤ)
  ab : m 212 = (base : ℤ)
  bc : m 21 = ((base+N*N : ℕ) : ℤ)
  ca : m 22 = ((base+N*N+N*N : ℕ) : ℤ)

structure Addresses (m : Memory) (base : ℕ) (p : Coord N) : Prop where
  ab : m 23 = (abAddr base p : ℤ)
  bc : m 24 = (bcAddr base p : ℤ)
  ca : m 25 = (caAddr base p : ℤ)

theorem Digits.keep (h : Digits m p) (frame : SameOutside (rg 20 6) m u) : Digits u p :=
  ⟨(frame 251 (by simp)).trans h.i, (frame 252 (by simp)).trans h.j,
   (frame 253 (by simp)).trans h.k⟩

theorem digit_checked (hN : 0 < N) (room : Room W base N) (dim : m 210 = (N : ℤ))
    (word : m 245 = (v : ℤ)) (hv : v.size ≤ W.width) :
    ∃ u, Checked W (block digitOps) m u early (List.replicate 5 none) ∧
      Digits u (decode hN v) := by
  have top := room.ctrl
  have wn : addressBits N ≤ (W.env 0).width := address_word room.dim
  have wv : addressBits v ≤ (W.env 0).width := data_word (z := (v : ℤ)) hv
  have wq : bits ((v : ℤ) / N) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv]
    exact (Nat.size_le_size (Nat.div_le_self v N)).trans wv
  have wr : bits ((v : ℤ) / N / N) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv, ← Int.natCast_ediv]
    exact (Nat.size_le_size ((Nat.div_le_self _ N).trans (Nat.div_le_self v N))).trans wv
  refine ⟨_, Checked.ops digitOps ?_ ?_ (by simp [digitOps, Named.Op.lower]) rfl rfl, ?_⟩
  · simp [digitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, dim, word, wn, wv, wq, wr]
    omega
  · simp [digitOps, writesIn, Named.Op.lower, Op.writeAddress, mem_early]
  · rw [decode_digits]
    constructor <;> simp [digitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      word, dim, digit, Int.natCast_emod, Int.natCast_ediv]

theorem base_checked (room : Room W base N) (dim : m 210 = (N : ℤ))
    (ptr : m 212 = (base : ℤ)) :
    ∃ u, Checked W (block baseOps) m u (rg 20 6) (List.replicate 3 none) ∧
      Bases u base N := by
  have top := room.ctrl
  have bound := room.tables
  have wn : addressBits N ≤ (W.env 0).width := address_word room.dim
  have wb : addressBits base ≤ (W.env 0).width := address_word (i := base) (by omega)
  have ws : bits ((N : ℤ) * N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wq : bits ((base : ℤ) + (N : ℤ)*N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  refine ⟨_, Checked.ops baseOps ?_ ?_ (by simp [baseOps, Named.Op.lower]) rfl rfl, ?_⟩
  · simp [baseOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, dim, ptr, wn, wb, ws, wq]
    omega
  · simp [baseOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [baseOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, dim, ptr]

/-- The inputs to each address-forming add fit the address budget. -/
theorem row_width {q : ℕ} (endRow : q + N*N ≤ W.hi) (i : Fin N) :
    addressBits q ≤ (W.env 0).width ∧ addressBits i.val ≤ (W.env 0).width ∧
    bits ((i.val : ℤ)*N) ≤ (W.env 0).width ∧
    bits ((q : ℤ) + (i.val : ℤ)*N) ≤ (W.env 0).width := by
  have stop := Edge.row_end i N
  refine ⟨address_word (i := q) (by omega), address_word (i := i.val) (by omega), ?_, ?_⟩
  · rw [← Nat.cast_mul]
    exact address_word (by omega)
  · rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)

theorem address_checked (room : Room W base N) (regs : Bases m base N) (d : Digits m p) :
    ∃ u, Checked W (block addressOps) m u (rg 20 6) (List.replicate 9 none) ∧
      Addresses u base p := by
  have top := room.ctrl
  have bound := room.tables
  have wn : addressBits N ≤ (W.env 0).width := address_word room.dim
  obtain ⟨wa, wi, si, ai⟩ := row_width (W := W) (q := base) (by omega) p.1
  obtain ⟨wb, wj, sj, bj⟩ := row_width (W := W) (q := base+N*N) (by omega) p.2.1
  obtain ⟨wc, wk, sk, ck⟩ := row_width bound p.2.2
  refine ⟨_, Checked.ops addressOps ?_ ?_ (by simp [addressOps, Named.Op.lower]) rfl rfl, ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul] at bj ck
  change bits (((base+N*N : ℕ) : ℤ)) ≤ _ at wb
  change bits (((base+N*N+N*N : ℕ) : ℤ)) ≤ _ at wc
  simp only [Nat.cast_add, Nat.cast_mul] at wb wc
  · simp [addressOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply,
      regs.dim, regs.ab, regs.bc, regs.ca, d.i, d.j, d.k, wn, wa, wi, si, ai, wb, wj, sj, bj, wc, wk, sk, ck]
    omega
  · simp [addressOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [addressOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      regs.dim, regs.ab, regs.bc, regs.ca, d.i, d.j, d.k, abAddr, bcAddr, caAddr]

theorem prepare_checked (hN : 0 < N) (room : Room W base N) (dim : m 210 = (N : ℤ))
    (ptr : m 212 = (base : ℤ)) (word : m 245 = (v : ℤ)) (hv : v.size ≤ W.width) :
    ∃ u, Checked W prepare m u early (List.replicate 17 none) ∧
      Digits u (decode hN v) ∧ Addresses u base (decode hN v) := by
  obtain ⟨a, digits, d⟩ := digit_checked hN room dim word hv
  have keep := digits.path.frame
  obtain ⟨b, bases, regs⟩ := base_checked room
    ((keep 210 (by simp [mem_early])).trans dim) ((keep 212 (by simp [mem_early])).trans ptr)
  obtain ⟨c, addr, out⟩ := address_checked room regs (d.keep bases.path.frame)
  have tail := bases.seq addr
  exact ⟨c, digits.seq (tail.mono Finset.subset_union_left), d.keep tail.path.frame, out⟩

#print axioms digit_checked
#print axioms address_checked
#print axioms prepare_checked

end CVPRelease.VerifyBlock
