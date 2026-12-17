import ExactCVP.ReleaseEmitPairsRow

/-! # Initialization and bounded reads from the raw triple buffer -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m : Mem} {p : Bases} {u n h D q : ℕ}

theorem init_from_count (room : 256 < W.hi) (size : h ≤ W.hi) (count : m 212 = (h : ℤ)) :
    ∃ v, Trace W (block initOps) m v 4 (rg 20 4) (List.replicate 4 none) ∧
      Constants v ∧ v 23 = (h : ℤ) := by
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have two : LinftySVP.Algorithm.bits 2 ≤ (W.env 0).width :=
    address_word (i := 2) (by omega)
  have three : LinftySVP.Algorithm.bits 3 ≤ (W.env 0).width :=
    address_word (i := 3) (by omega)
  have safe : safeBlock W initOps m := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      count, Middle.addrWidth size, one, two, three]
    omega
  have put : writesIn (rg 20 4) initOps m := by
    simp [initOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, Trace.ops initOps safe put (by simp [initOps, Named.Op.lower]) rfl rfl, ⟨?_,?_,?_⟩,
    ?_⟩ <;> simp [initOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, count]

theorem init_exact (lay : Layout W p u n h) (arg : Args p u n h D m) :
    ∃ v, Trace W (block initOps) m v 4 (rg 20 4) (List.replicate 4 none) ∧
      Constants v ∧ v 23 = (h : ℤ) :=
  init_from_count lay.room lay.count arg.count

theorem locate_exact (lay : Layout W p u n h) (arg : Args p u n h D m) (c : Constants m)
    (k : Fin h) (count : m 23 = ((k.val+1 : ℕ) : ℤ)) :
    ∃ v, Trace W (block locateOps) m v 4 (rg 23 3) (List.replicate 4 none) ∧
      v 23 = (k.val : ℤ) ∧ v 24 = ((forward k).val : ℤ) ∧
      v 25 = ((p.hits+3*(forward k).val : ℕ) : ℤ) := by
  have room := lay.room
  have hi := lay.hitsEnd
  have off : (h : ℤ) - ((k.val : ℤ)+1) = ((forward k).val : ℤ) := by simpa using offset k
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have three : LinftySVP.Algorithm.bits 3 ≤ (W.env 0).width :=
    address_word (i := 3) (by omega)
  have wc : LinftySVP.Algorithm.bits ((k.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wp : LinftySVP.Algorithm.bits (3 * ((forward k).val : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := 3*(forward k).val) (by omega)
  have safe : safeBlock W locateOps m := by
    simp [locateOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      arg.count, arg.hits, c.one, c.three, count, off, wc, wp, one, three]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn (rg 23 3) locateOps m := by
    simp [locateOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, Trace.ops locateOps safe put (by simp [locateOps, Named.Op.lower]) rfl rfl, ?_⟩
  simp [locateOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, arg.count, arg.hits, c.one, c.three, count, off]

/-- Exactly three loads. Zero is a valid ID in any field, and there is no
fourth load to detect the end of a burst. -/
theorem fetch_exact {t : Hit u} (lo : 256 < q) (hi : q+3 ≤ W.hi) (ids : u ≤ W.hi)
    (one : m 20 = 1) (ptr : m 25 = (q : ℤ)) (triple : Middle.Triple m q t) :
    ∃ v, Trace W (block fetchOps) m v 5 (rg 25 4) (fetchLog q t) ∧
      v 26 = (t.1.val : ℤ) ∧ v 27 = (t.2.1.val : ℤ) ∧ v 28 = (t.2.2.val : ℤ) := by
  obtain ⟨trig, left, right⟩ := triple
  have e1 : ((q : ℤ)+1).toNat = q+1 := by omega
  have e2 : ((q : ℤ)+1+1).toNat = q+2 := by omega
  have ne1 (r : ℕ) (hr : r ≤ 256) : q+1 ≠ r := by omega
  have ne2 (r : ℕ) (hr : r ≤ 256) : q+2 ≠ r := by omega
  have w1 : LinftySVP.Algorithm.bits ((q : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w2 : LinftySVP.Algorithm.bits ((q : ℤ)+1+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Int.natCast_succ]
    exact address_word (by omega)
  have unit : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have safe : safeBlock W fetchOps m := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      ptr, one, trig, left, right, e1, e2, ne1, ne2, w1, w2, unit]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn (rg 25 4) fetchOps m := by
    simp [fetchOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  have log : blockLog fetchOps m = fetchLog q t := by
    simp [fetchOps, fetchLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply,
      ptr, one, trig, left, right, e1, e2, ne1, ne2]
  refine ⟨_, Trace.ops fetchOps safe put (by simp [fetchOps, Named.Op.lower]) log rfl, ?_⟩
  simp [fetchOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, ptr, one, trig, left, right, e1, e2, ne1, ne2]

end CVPRelease.EmitPairs
