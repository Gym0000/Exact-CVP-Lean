import ExactCVP.ReleaseBucketDrawCode

/-! # The binary logarithm and the writer arguments -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

variable {w : Window} {m : LinftySVP.Algorithm.Memory} {u n Q b p i a : ℕ}

theorem cap_le (pos : 0 < u) (hi : i ≤ k u) : (2:ℕ)^i ≤ u :=
  (Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self 2 pos.ne')

theorem index_le (pos : 0 < u) (hi : i ≤ k u) : i ≤ u :=
  (Nat.lt_two_pow_self (n := i)).le.trans (cap_le pos hi)

/-- The signed test is positive exactly when the next doubling still fits. -/
structure Counter (m : LinftySVP.Algorithm.Memory) (u i : ℕ) : Prop where
  index : m 203 = (i : ℤ)
  power : m 204 = ((2 : ℤ)^i)
  one : m 20 = 1
  limit : m 21 = (u : ℤ) + 1
  test : m 23 = (u : ℤ) + 1 - (2 : ℤ)^(i+1)

theorem Counter.transfer (c : Counter m u i) : Counter (m.update ctl 1) u i := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl,
    c.index, c.power, c.one, c.limit, c.test]

theorem Counter.positive (c : Counter m u i) (pos : 0 < u) :
    0 < m 23 ↔ i < k u := by
  change 0 < m 23 ↔ i+1 ≤ Nat.log 2 u
  rw [c.test, sub_pos, Nat.le_log_iff_pow_le (by decide) pos.ne']
  have eq : (2 : ℤ)^(i+1) = ((2^(i+1) : ℕ) : ℤ) := by simp
  rw [eq]
  omega

theorem Counter.test_bound (c : Counter m u i) (room : Room w u n Q p)
    (pos : 0 < u) (hi : i ≤ k u) : LinftySVP.Algorithm.bits (m 23) ≤ (w.env 0).width := by
  have cap : (2 : ℤ)^i ≤ u := by exact_mod_cast cap_le pos hi
  have nz : 0 ≤ (2 : ℤ)^i := by positivity
  have small : (m 23).natAbs ≤ ceiling u n Q p := by
    rw [c.test, pow_succ, ← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    unfold ceiling
    omega
  exact data_word (w := w) (z := m 23) ((Nat.size_le_size small).trans room.wide)

theorem init_ok (room : Room w u n Q p) (e : Entry m u n Q b p) :
    Pilot.B.DrawBlock w initOps m logWrites (fun v => Counter v u 0) := by
  have reg := room.reg
  have zero : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have two : LinftySVP.Algorithm.bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  have count : LinftySVP.Algorithm.addressBits u ≤ (w.env 0).width :=
    room.word (x := u) (by unfold ceiling; omega)
  have limit : LinftySVP.Algorithm.bits ((u : ℤ)+1) ≤ (w.env 0).width := by
    simpa using room.word (x := u+1) (by unfold ceiling; omega)
  constructor
  · simp [initOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, e.count, zero, one, two, count, limit]
    omega
  · simp [initOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, logWrites]
  · constructor <;> simp [initOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, e.count]

theorem double_ok (room : Room w u n Q p) (pos : 0 < u) (hi : i < k u)
    (c : Counter m u i) :
    Pilot.B.DrawBlock w doubleOps m logWrites (fun v => Counter v u (i+1)) := by
  have reg := room.reg
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have idx : LinftySVP.Algorithm.addressBits i ≤ (w.env 0).width :=
    room.word (x := i) ((index_le pos hi.le).trans (by unfold ceiling; omega))
  have limit : LinftySVP.Algorithm.bits ((u : ℤ)+1) ≤ (w.env 0).width := by
    simpa using room.word (x := u+1) (by unfold ceiling; omega)
  have power (a : ℕ) (ha : a ≤ k u + 1) : LinftySVP.Algorithm.bits ((2 : ℤ)^a) ≤ (w.env 0).width := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    rw [pow_succ] at le
    have := cap_le pos (le_refl (k u))
    simpa using room.word (x := 2^a) (by unfold ceiling; omega)
  have now := power i (by omega)
  have twice := power (i+1) (by omega)
  have next := power (i+1+1) (by omega)
  rw [pow_succ, mul_two] at twice
  rw [pow_succ, mul_two, pow_succ, mul_two] at next
  constructor
  · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, c.index, c.power, c.one, c.limit,
      one, idx, limit, now, twice, next]
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, logWrites]
  · constructor <;> simp [doubleOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, c.index, c.power, c.one, c.limit, pow_succ, mul_two]

theorem loop_exact (room : Room w u n Q p) (pos : 0 < u)
    (remaining : i + a = k u) (c : Counter m u i) :
    Exact w logLoop m (7*a+3) logWrites (fun v => Counter v u (k u)) := by
  have ctrl : ctl ∈ logWrites := by decide
  have reg : ctl < w.hi := (show ctl < 257 by decide).trans room.reg
  induction a generalizing i m with
  | zero =>
    have eq : i = k u := by omega
    subst i
    have off : ¬0 < m 23 := by rw [c.positive pos]; omega
    exact ⟨_, Steps.whileDone off reg (c.test_bound room pos le_rfl), c.transfer,
      (SameOutside.refl logWrites m).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ a ih =>
    have hi : i < k u := by omega
    have on := (c.positive pos).mpr hi
    have cert := double_ok room pos hi c
    have body := Steps.block doubleOps cert.safe
    have pre := prefixIn_block doubleOps cert.safe cert.writes
    obtain ⟨v, tail, done, fr, wr⟩ := ih (i := i+1) (by omega) cert.result.transfer
    rw [show 7*(a+1)+3 = 1+4+2+(7*a+3) by omega]
    exact ⟨v, Steps.whileMore on reg (c.test_bound room pos hi.le) body tail, done,
      ((evalBlock_frame cert.writes).update ctrl 1).trans fr,
      prefixIn_whileMore on ctrl body pre wr⟩

theorem log_exact (room : Room w u n Q p) (pos : 0 < u) (e : Entry m u n Q b p) :
    Exact w logText m (logTicks u) logWrites (fun v => Counter v u (k u)) := by
  have init := Exact.block (init_ok room e)
  have path := init.seq (fun _ _ c => loop_exact room pos (Nat.zero_add (k u)) c)
  rw [Finset.union_self] at path
  exact path

#print axioms logText
#print axioms log_exact

end CVPRelease.BucketDraw
