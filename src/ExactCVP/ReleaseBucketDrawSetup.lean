import ExactCVP.ReleaseBucketDrawLog

/-! # Calling convention at the two ends of the tape writer -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

variable {w : Window} {m v : LinftySVP.Algorithm.Memory} {u n Q b p : ℕ}

theorem Room.nat (a : Room w u n Q p) {x : ℕ} (hx : x ≤ ceiling u n Q p) :
    LinftySVP.Algorithm.addressBits x ≤ (w.env 0).width := a.word hx

theorem Room.count (a : Room w u n Q p) : LinftySVP.Algorithm.addressBits u ≤ (w.env 0).width :=
  a.nat (by unfold ceiling; omega)

theorem Room.rank (a : Room w u n Q p) : LinftySVP.Algorithm.addressBits n ≤ (w.env 0).width :=
  a.nat (by unfold ceiling; omega)

theorem Room.base (a : Room w u n Q p) : LinftySVP.Algorithm.addressBits p ≤ (w.env 0).width :=
  address_word ((Nat.le_add_right ..).trans a.top)

theorem Room.index (a : Room w u n Q p) : LinftySVP.Algorithm.addressBits (k u) ≤ (w.env 0).width :=
  address_word (i := k u) (by have := a.top; unfold len at this; omega)

structure LogResult (m : LinftySVP.Algorithm.Memory) (u : ℕ) : Prop where
  index : m 203 = (k u : ℤ)
  power : m 204 = (2 : ℤ)^k u

theorem args_ok (room : Room w u n Q p) (e : Entry m u n Q b p)
    (c : Counter m u (k u)) :
    Pilot.B.DrawBlock w argsOps m arguments
      (fun z => Args z p (len u n) ∧ LogResult z u) := by
  have reg := room.reg
  have zero : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have prod : LinftySVP.Algorithm.bits ((k u : ℤ) * n) ≤ (w.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (i := k u * n) (by have := room.top; unfold len at this; omega)
  constructor
  · simp [argsOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      e.base, e.rank, c.index, zero, room.base, room.rank, room.index, prod]
    omega
  · simp [argsOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, arguments]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals simp [argsOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, e.base, e.rank, c.index, c.power, len]

theorem setup_exact (room : Room w u n Q p) (pos : 0 < u) (e : Entry m u n Q b p) :
    Exact w setup m (setupTicks u) setupWrites
      (fun z => Args z p (len u n) ∧ LogResult z u) := by
  apply (log_exact room pos e).seq
  intro v fr c
  have ev := e.frame fr (by intro i lo hi; simp [logWrites]; omega)
  exact Exact.block (args_ok room ev c)

theorem setup_runs (room : Room w u n Q p) (pos : 0 < u) (e : Entry m u n Q b p) :
    Runs w setup m (setupTicks u) setupWrites
      (fun z => Args z p (len u n) ∧ LogResult z u) :=
  (setup_exact room pos e).runs

theorem LogResult.writer (c : LogResult m u) (high : 257 < p)
    (fr : SameOutside (tapeWrites p (len u n)) m v) : LogResult v u := by
  have away (i : ℕ) (hi : i = 203 ∨ i = 204) : v i = m i := by
    apply fr
    simp only [tapeWrites, descriptors, writerRegs, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  exact ⟨(away 203 (by decide)).trans c.index, (away 204 (by decide)).trans c.power⟩

/-- Prefix of the pilot descriptor through the start of the row buffer. -/
structure Front (m : LinftySVP.Algorithm.Memory) (u n Q p : ℕ) : Prop where
  rank : m 201 = (n : ℤ)
  count : m 202 = (u : ℤ)
  index : m 203 = (k u : ℤ)
  power : m 204 = (2 : ℤ)^k u
  quota : m 205 = (Q : ℤ)
  offset : m 206 = (ep u n p : ℤ)
  matrix : m 207 = (p : ℤ)
  rows : m 208 = (xp u n p : ℤ)

theorem fields_ok (room : Room w u n Q p) (e : Entry m u n Q b p)
    (c : LogResult m u) (a : Prepared m p (len u n)) :
    Pilot.B.DrawBlock w fields m fieldWrites (fun z => Front z u n Q p) := by
  have reg := room.reg
  have zero : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have quota := room.nat (x := Q) (by unfold ceiling; omega)
  have stop : m 208 = (xp u n p : ℤ) := by rw [xp_eq]; exact a.stop
  have last : LinftySVP.Algorithm.addressBits (xp u n p) ≤ (w.env 0).width :=
    address_word ((xp_eq ..).le.trans room.top)
  constructor
  · simp [fields, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply, e.base, e.count,
      e.quota, e.rank, c.index, stop, zero, room.base, room.rank, room.count, quota,
      room.index, last]
    omega
  · simp [fields, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, fieldWrites]
  · constructor <;> simp [fields, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, e.base, e.count, e.rank, e.quota, c.index, c.power, stop, xp]

#print axioms setup
#print axioms setup_runs
#print axioms fields_ok

end CVPRelease.BucketDraw
