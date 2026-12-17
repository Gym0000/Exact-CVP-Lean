import ExactCVP.ReleaseDockCode

/-! # Evaluation and operand safety of the descriptor calculations -/

namespace CVPRelease.Dock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot.B (DrawBlock)

variable {W : Window} {base N h : ℕ} {u : Memory}

/-- Append a block while retaining its smaller local frame for the next proof. -/
theorem append_block {a c : Ops} {E F : Finset ℕ} {mid post : Memory → Prop}
    (first : DrawBlock W a u E mid) (sub : E ⊆ F)
    (next : ∀ v, SameOutside E u v → mid v → DrawBlock W c v F post) :
    DrawBlock W (a ++ c) u F post := by
  have tail := next _ (evalBlock_frame first.writes) first.result
  clear next
  induction a generalizing u with
  | nil => exact tail
  | cons op os ih =>
    have rest := ih (u := (op.lower LinftySVP.Layered.Main.bank 0).eval u false)
      ⟨first.safe.2.2, first.writes.2, first.result⟩ tail
    exact ⟨⟨first.safe.1, first.safe.2.1, rest.safe⟩, ⟨sub first.writes.1, rest.writes⟩,
      rest.result⟩

theorem table_ok (b : Room W base N h) (a : Scalars base N h u) :
    DrawBlock W tableOps u {20,213} (fun v => v 20 = 3 ∧ v 213 = (dst base N : ℤ)) := by
  have hi := b.high
  have bound := dst_le_bank base N h
  rw [dst] at bound
  have side : addressBits N ≤ (W.env 0).width :=
    b.word ((Nat.le_mul_self N).trans (by omega))
  have start : addressBits base ≤ (W.env 0).width := b.word (by omega)
  have three : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have sq : bits ((N : ℤ)*N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact b.word (by omega)
  have triple : bits (3*((N : ℤ)*N)) ≤ (W.env 0).width := by
    simpa using b.word (x := 3*(N*N)) (by omega)
  constructor
  · simp [tableOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, a.dim, a.dest, side, start, three, sq, triple]
    omega
  · simp [tableOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [tableOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, a.dim, a.dest, dst]

theorem field_ok (b : Room W base N h) (side : u 211 = (padSize N h : ℤ))
    (three : u 20 = 3) (dest : u 213 = (dst base N : ℤ)) :
    DrawBlock W fieldOps u {20,21,200,204} (fun v =>
      v 20 = 1 ∧ v 21 = (OutStream.zwtCount (padSize N h) : ℤ) ∧
      v 204 = (p base N h : ℤ) ∧ v 200 = (p base N h : ℤ)) := by
  let P := padSize N h
  have hi := b.high
  have bound : dst base N + (1 + 3*(P*P)) ≤ bank base N h := p_le_bank base N h
  have wp : addressBits P ≤ (W.env 0).width :=
    b.word ((Nat.le_mul_self P).trans (by omega))
  have wd : addressBits (dst base N) ≤ (W.env 0).width := b.word (dst_le_bank base N h)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w3 : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have sq : bits ((P : ℤ)*P) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact b.word (by omega)
  have triple : bits (3*((P : ℤ)*P)) ≤ (W.env 0).width := by
    simpa using b.word (x := 3*(P*P)) (by omega)
  have count : bits (1 + 3*((P : ℤ)*P)) ≤ (W.env 0).width := by
    simpa using b.word (x := 1 + 3*(P*P)) (by omega)
  change u 211 = (P : ℤ) at side
  constructor
  · simp [fieldOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, side, three, dest, wp, wd, one, w3, sq, triple, count]
    omega
  · simp [fieldOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fieldOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side, three,
      dest, p, OutStream.zwtCount, P]

theorem payload_ok (b : Room W base N h) (len : u 249 = (Walk.multiplierBits N h : ℤ))
    (count : u 21 = (OutStream.zwtCount (padSize N h) : ℤ)) :
    DrawBlock W payloadOps u {21,22,220} (fun v =>
      v 21 = (reserve (padSize N h) (Walk.multiplierBits N h) : ℤ)) := by
  let m := Walk.multiplierBits N h
  let P := padSize N h
  have hi := b.high
  have bound : p base N h + 1 + (22*m+2)*OutStream.zwtCount P + m ≤ bank base N h :=
    le_rfl
  have factor := Nat.le_mul_of_pos_right (22*m+2)
    (show 0 < OutStream.zwtCount P by unfold OutStream.zwtCount; omega)
  have fields := Nat.le_mul_of_pos_left (OutStream.zwtCount P) (show 0 < 22*m+2 by omega)
  have wm : addressBits m ≤ (W.env 0).width := b.word (x := m) (by omega)
  have wc : addressBits (OutStream.zwtCount P) ≤ (W.env 0).width := b.word (x := OutStream.zwtCount P) (by omega)
  have two : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have lit : bits (22 : ℤ) ≤ (W.env 0).width := address_word (i := 22) (by omega)
  have prod : bits (22*(m : ℤ)) ≤ (W.env 0).width := by
    simpa using b.word (x := 22*m) (by omega)
  have add : bits (22*(m : ℤ)+2) ≤ (W.env 0).width := by
    simpa using b.word (x := 22*m+2) (by omega)
  change u 249 = (m : ℤ) at len
  change u 21 = (OutStream.zwtCount P : ℤ) at count
  constructor
  · simp [payloadOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, len, count, two, lit, prod, add, wm, wc]
    omega
  · simp [payloadOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [payloadOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, len, count,
      reserve, m, P]

theorem bank_ok (b : Room W base N h) (len : u 249 = (Walk.multiplierBits N h : ℤ))
    (one : u 20 = 1) (amt : u 21 = (reserve (padSize N h) (Walk.multiplierBits N h) : ℤ))
    (head : u 204 = (p base N h : ℤ)) :
    DrawBlock W bankOps u {220} (fun v => v 220 = (bank base N h : ℤ)) := by
  let m := Walk.multiplierBits N h
  let q := p base N h
  let r := reserve (padSize N h) m
  have hi := b.high
  have bound : q + 1 + r + m ≤ bank base N h := le_rfl
  have wm : addressBits m ≤ (W.env 0).width := b.word (x := m) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := b.word (x := q) (by omega)
  have wr : addressBits r ≤ (W.env 0).width := b.word (x := r) (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have first : bits ((q : ℤ)+1) ≤ (W.env 0).width := by
    simpa using b.word (x := q+1) (by omega)
  have last : bits ((q : ℤ)+1+r) ≤ (W.env 0).width := by
    simpa using b.word (x := q+1+r) (by omega)
  change u 249 = (m : ℤ) at len
  change u 204 = (q : ℤ) at head
  change u 21 = (r : ℤ) at amt
  constructor
  · simp [bankOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, len, one, amt, head, w1, wm, wq, wr, first, last]
    omega
  · simp [bankOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [bankOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, len, one, amt,
      head, bank, q, r, m]

#print axioms table_ok
#print axioms field_ok
#print axioms payload_ok
#print axioms bank_ok

end CVPRelease.Dock
