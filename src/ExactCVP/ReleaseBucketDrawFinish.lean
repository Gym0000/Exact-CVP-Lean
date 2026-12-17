import ExactCVP.ReleaseBucketDrawSetup

/-! # Descriptor completion without touching the future arrays -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

variable {w : Window} {m : LinftySVP.Algorithm.Memory} {u n Q b p : ℕ}

structure TablesAt (m : LinftySVP.Algorithm.Memory) (u n p : ℕ) : Prop where
  left : m 209 = (l u n p : ℤ)
  right : m 210 = (r u n p : ℤ)
  hist : m 211 = (h u n p : ℤ)

theorem tables_ok (room : Room w u n Q p) (e : Entry m u n Q b p)
    (f : Front m u n Q p) :
    Pilot.B.DrawBlock w tables m tableWrites (fun z => TablesAt z u n p) := by
  have reg := room.reg
  have nonneg := Nat.zero_le ((2 : ℕ)^k u)
  have last : LinftySVP.Algorithm.addressBits (xp u n p) ≤ (w.env 0).width :=
    address_word ((xp_eq ..).le.trans room.top)
  have bound : h u n p ≤ ceiling u n Q p := by unfold ceiling out j; omega
  unfold h r l at bound
  have prod : LinftySVP.Algorithm.bits ((u : ℤ)*n) ≤ (w.env 0).width := by
    simpa using room.word (x := u*n) (by omega)
  have left : LinftySVP.Algorithm.bits ((xp u n p : ℤ) + u*n) ≤ (w.env 0).width := by
    simpa using room.word (x := xp u n p + u*n) (by omega)
  have right : LinftySVP.Algorithm.bits ((xp u n p : ℤ) + u*n + u) ≤ (w.env 0).width := by
    simpa using room.word (x := xp u n p + u*n + u) (by omega)
  constructor
  · simp [tables, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      e.count, e.rank, f.rows, room.rank, room.count, prod, last, left, right]
    omega
  · simp [tables, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, tableWrites]
  · constructor <;> simp [tables, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, e.count, e.rank, f.rows, l, r, h]

theorem ends_ok (room : Room w u n Q p) (e : Entry m u n Q b p)
    (power : m 204 = (2 : ℤ)^k u) (t : TablesAt m u n p) :
    Pilot.B.DrawBlock w ends m endWrites
      (fun z => z 212 = (j u n p : ℤ) ∧ z 213 = (out u n p : ℤ)) := by
  have reg := room.reg
  have nonneg := Nat.zero_le ((2 : ℕ)^k u)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have bound : out u n p ≤ ceiling u n Q p := by unfold ceiling; omega
  unfold out j at bound
  have hist := room.nat (x := h u n p) (by omega)
  have cap : LinftySVP.Algorithm.bits ((2 : ℤ)^k u) ≤ (w.env 0).width := by
    simpa using room.word (x := 2^k u) (by omega)
  have pair : LinftySVP.Algorithm.bits ((2 : ℤ)^k u + 2^k u) ≤ (w.env 0).width := by
    simpa using room.word (x := 2^k u + 2^k u) (by omega)
  have size : LinftySVP.Algorithm.bits ((2 : ℤ)^k u + 2^k u + u) ≤ (w.env 0).width := by
    simpa using room.word (x := 2^k u + 2^k u + u) (by omega)
  have second : LinftySVP.Algorithm.bits ((h u n p : ℤ) + (2^k u + 2^k u + u)) ≤ (w.env 0).width := by
    simpa using room.word (x := h u n p + (2^k u + 2^k u + u)) (by omega)
  have stop : LinftySVP.Algorithm.bits ((h u n p : ℤ) + (2^k u + 2^k u + u) +
      (2^k u + 2^k u + u)) ≤ (w.env 0).width := by
    simpa using room.word (x := h u n p + (2^k u + 2^k u + u) + (2^k u + 2^k u + u))
      (by omega)
  constructor
  · simp [ends, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      e.count, power, t.hist, room.count, one, hist, cap, pair, size, second, stop]
    omega
  · simp [ends, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, endWrites]
  · simp [ends, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      e.count, power, t.hist, out, j, add_assoc]

theorem finish_exact (room : Room w u n Q p) (e : Entry m u n Q b p)
    (c : LogResult m u) (a : Prepared m p (len u n)) :
    Exact w finish m 16 finishWrites (fun z => Desc z u n Q p) := by
  apply (Exact.block (fields_ok room e c a)).seq (d' := 10)
  intro v fr f
  have ev := e.frame fr (by intro i lo hi; simp [fieldWrites]; omega)
  apply (Exact.block (tables_ok room ev f)).seq (d' := 6)
  intro x fx t
  have ex := ev.frame fx (by intro i lo hi; simp [tableWrites]; omega)
  have pow := (fx 204 (by decide)).trans f.power
  apply (Exact.block (ends_ok room ex pow t)).result
  intro z fz done
  have both := fx.union_trans fz
  refine ⟨(both 201 (by decide)).trans f.rank, (both 202 (by decide)).trans f.count,
    (both 203 (by decide)).trans f.index, ?_, (both 205 (by decide)).trans f.quota,
    (both 206 (by decide)).trans f.offset, (both 207 (by decide)).trans f.matrix,
    (both 208 (by decide)).trans f.rows, (fz 209 (by decide)).trans t.left,
    (fz 210 (by decide)).trans t.right, (fz 211 (by decide)).trans t.hist, done⟩
  simpa using (both 204 (by decide)).trans f.power

theorem finish_runs (room : Room w u n Q p) (e : Entry m u n Q b p)
    (c : LogResult m u) (a : Prepared m p (len u n)) :
    Runs w finish m 16 finishWrites (fun z => Desc z u n Q p) :=
  (finish_exact room e c a).runs

theorem keep_tape {v : LinftySVP.Algorithm.Memory} {L : ℕ} {t : Tape L} (high : 257 < p)
    (fr : SameOutside finishWrites m v) (old : Resident m p t) : Resident v p t := by
  intro i
  refine (fr _ ?_).trans (old i)
  simp only [finishWrites, fieldWrites, tableWrites, endWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms finish
#print axioms finish_runs
#print axioms keep_tape

end CVPRelease.BucketDraw

