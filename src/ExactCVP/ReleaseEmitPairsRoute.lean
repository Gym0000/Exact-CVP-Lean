import ExactCVP.ReleaseEmitPairsRead

/-! # Trigger quotient and selection of the two input rows and output row -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m : Mem} {p : Bases} {u n h D z : ℕ}

/-- Effective route addresses are computed independently of the endpoint IDs. -/
theorem route_exact (lay : Layout W p u n h) (arg : Args p u n h D m)
    (i : Fin h) (t : Fin u) (idx : m 24 = (i.val : ℤ)) (trigger : m 26 = (t.val : ℤ))
    (word : m (p.r+t.val) = (z : ℤ)) (wz : z.size ≤ (W.env 0).width)
    (wd : D.size ≤ (W.env 0).width) :
    ∃ v, Trace W (block routeOps) m v 5 (insert (p.outR+i.val) {26,29})
      (routeLog (p.r+t.val) (p.outR+i.val) z D) ∧
      v (p.outR+i.val) = ((z/D : ℕ) : ℤ) := by
  have lo := lay.rHigh
  have hi := lay.rEnd
  have dest := lay.outREnd
  have read : ((p.r : ℤ) + t.val).toNat = p.r+t.val := by omega
  have store : ((p.outR : ℤ) + i.val).toNat = p.outR+i.val := by omega
  have ne : p.r+t.val ≠ 26 := by omega
  have wa : LinftySVP.Algorithm.bits ((p.r : ℤ) + t.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wc : LinftySVP.Algorithm.bits ((p.outR : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have val : LinftySVP.Algorithm.addressBits z ≤ (W.env 0).width := wz
  have div : LinftySVP.Algorithm.addressBits D ≤ (W.env 0).width := wd
  have quotient : LinftySVP.Algorithm.bits ((z : ℤ) / D) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv]
    exact (Nat.size_le_size (Nat.div_le_self z D)).trans wz
  have safe : safeBlock W routeOps m := by
    simp [routeOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      idx, trigger, arg.r, arg.outR, arg.divisor, read, store, ne, word, wa, wc, val, div, quotient]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn (insert (p.outR+i.val) {26,29}) routeOps m := by
    simp [routeOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, idx, arg.outR, store]
  have log : blockLog routeOps m = routeLog (p.r+t.val) (p.outR+i.val) z D := by
    simp [routeOps, routeLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply, idx, trigger, arg.r,
      arg.outR, arg.divisor, read, store, ne, word, Int.natCast_ediv]
  refine ⟨_, Trace.ops routeOps safe put (by simp [routeOps, Named.Op.lower]) log rfl, ?_⟩
  simp [routeOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, idx, trigger, arg.r, arg.outR, arg.divisor, read, store, ne, word,
    Int.natCast_ediv]

/-- Each multiplication produces an in-window offset. When n=0 the row
bases need not be dereferenceable. -/
theorem base_exact (lay : Layout W p u n h) (arg : Args p u n h D m) (consts : Constants m)
    (i : Fin h) (l r : Fin u) (idx : m 24 = (i.val : ℤ))
    (left : m 27 = (l.val : ℤ)) (right : m 28 = (r.val : ℤ)) :
    ∃ v, Trace W (block baseOps) m v 7 (rg 27 4) (List.replicate 7 none) ∧
      RowArgs (p.x+l.val*n) (p.x+r.val*n) (p.outX+i.val*n) n v ∧ v 30 = (n : ℤ) := by
  have sp := lay.rowSpace i l r
  have hl := sp.leftEnd
  have hr := sp.rightEnd
  have ho := sp.outEnd
  have room := lay.room
  have ids := lay.ids
  have count := lay.count
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have prod (j : ℕ) (hj : j*n ≤ W.hi) :
      LinftySVP.Algorithm.bits ((j : ℤ) * n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word hj
  have safe : safeBlock W baseOps m := by
    simp [baseOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      idx, left, right, arg.dim, arg.x, arg.outX, consts.one, one,
      prod l.val (by omega), prod r.val (by omega), prod i.val (by omega)]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn (rg 27 4) baseOps m := by
    simp [baseOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, Trace.ops baseOps safe put (by simp [baseOps, Named.Op.lower]) rfl rfl,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [baseOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, idx, left, right, arg.dim, arg.x, arg.outX, consts.one, consts.two]

#print axioms route_exact
#print axioms base_exact

end CVPRelease.EmitPairs
