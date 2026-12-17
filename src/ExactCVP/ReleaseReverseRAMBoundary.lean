import ExactCVP.ReleaseReverseRAMArrays

/-! # Empty cut, zero dimension and full cut -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

def emptyWrites : Finset ℕ := {20, 21, 22, 256}

/-- The seed instructions and two failed loop tests take exactly nine
steps. The zero counter is the only word required from the caller. -/
theorem empty_exact (room : 256 < W.hi) (zero : m 251 = 0) :
    ∃ u, Steps W text m u 9 ∧ SameOutside emptyWrites m u ∧ PrefixIn text m 9 emptyWrites ∧
      u 20 = 0 ∧ u 21 = 0 ∧ u 22 = 1 ∧ u 251 = 0 ∧ u 256 = 1 := by
  let v := evalBlock seedOps m
  have wr : writesIn emptyWrites seedOps m := by
    simp [emptyWrites, seedOps, writesIn, Named.Op.lower, writeAddress]
  have safe : safeBlock W seedOps m := by
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp [seedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses, operands,
      Finsupp.update_apply, zero]
    omega
  have h20 : v 20 = 0 := by
    simp [v, seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero]
  have ctrl : ctl ∈ emptyWrites := by decide
  have h251 : v.update ctl 1 251 = 0 :=
    ((SameOutside.update_singleton v ctl 1) 251 (by decide)).trans
      ((evalBlock_frame wr 251 (by decide)).trans zero)
  have first := Steps.whileDone (r := r[20]) (body := block zeroOps) (m := v)
    (by change ¬0 < v 20; omega) room (by change bits (v 20) ≤ _; rw [h20]; exact Nat.zero_le _)
  have last := Steps.whileDone (r := r[251]) (body := body) (m := v.update ctl 1)
    (by change ¬0 < v.update ctl 1 251; omega) room
    (by change bits (v.update ctl 1 251) ≤ _; rw [h251]; exact Nat.zero_le _)
  have pr := prefixIn_whileDone (r := r[20]) (body := block zeroOps) (m := v)
    (by change ¬0 < v 20; omega) ctrl
  have pl := prefixIn_whileDone (r := r[251]) (body := body) (m := v.update ctl 1)
    (by change ¬0 < v.update ctl 1 251; omega) ctrl
  have seed := Steps.block seedOps safe
  refine ⟨_, (seed.seq first).seq last, ((evalBlock_frame wr).update ctrl 1).update ctrl 1,
    ?_, ?_⟩
  · have pre := prefixIn_seq (seed.seq first)
      (prefixIn_seq seed (prefixIn_block seedOps safe wr) pr) pl
    rw [Finset.union_self, Finset.union_self] at pre
    exact pre
  · simp [v, seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero,
      show ctl = 256 from rfl]

/-- Zero columns require no vector address, positive precision, scale or tape. -/
theorem zero_dimension (x : Problem 0 0 D 0 w p) (vec : ℕ) (room : 256 < W.hi)
    (zero : m 251 = 0) :
    Runs W text m (ticks 0 0 H Y p) emptyWrites (fun u =>
      WordsAt u vec (vw x.answer) ∧ u 251 = 0 ∧ u 249 = m 249 ∧ u 244 = m 244) := by
  obtain ⟨u, path, frame, pre, _, _, _, count, _⟩ := empty_exact room zero
  exact ⟨u, 9, path, by simp [ticks_eq], ⟨fun j => by
    have := j.isLt.trans_eq (show (vw x.answer).length = 0 from List.length_ofFn)
    omega, count, frame 249 (by decide), frame 244 (by decide)⟩, frame, pre⟩

/-- For k = 0 the entire suffix survives even with unused registers
and arbitrary tape contents. -/
theorem empty_cut (x : Problem d r D 0 w p) (vec : ℕ) (room : 256 < W.hi)
    (zero : m 251 = 0) (high : 256 < vec) (suffix : WordsAt m vec (vw x.y)) :
    Runs W text m 9 emptyWrites (fun u => WordsAt u vec (vw x.answer) ∧ u 251 = 0) := by
  obtain ⟨u, path, fr, pre, _, _, _, count, _⟩ := empty_exact room zero
  refine ⟨u, 9, path, le_rfl, ⟨?_, count⟩, fr, pre⟩
  apply CenterRAM.coord_fields.mpr
  intro j
  rw [Problem.answer, ChartBasis.concat_of_le _ _ j (Nat.zero_le _)]
  refine (fr _ ?_).trans (CenterRAM.coord_fields.mp suffix j)
  simp only [emptyWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A full cut has no suffix precondition. Every initial coordinate
may contain arbitrary data and every output cell is a sampled integer. -/
theorem full_cut (x : Problem d r D (15*d+r) w p)
    (b : Layout W a (15*d+r) (15*d+r) w p H Y) (g : Bounds x H Y)
    (regs : WordsAt m 248 (header a (15*d+r) (15*d+r) w p))
    (rows : WordsAt m a.rows x.rows) (pairs : WordsAt m a.qs x.widths)
    (tags : Pilot.B.Tagged m a.src (List.ofFn x.tape)) :
    Runs W text m (ticks (15*d+r) (15*d+r) H Y p) (writes a.vec (15*d+r)) (fun u =>
      Result x a H Y u ∧ WordsAt u a.vec (vw (program w p x.q x.c x.tape))) := by
  have suf : WordsAt m (a.vec+(15*d+r)) (vw x.y) := by
    intro j
    have hj : j.val < 15*d+r-(15*d+r) := j.isLt.trans_eq List.length_ofFn
    omega
  apply (runs b g (input_iff.mpr ⟨regs, rows, pairs, suf, tags⟩)).result
  exact fun _ _ out => ⟨out, CenterRAM.coord_fields.mpr out.entry⟩

#print axioms empty_exact
#print axioms zero_dimension
#print axioms empty_cut
#print axioms full_cut

end CVPRelease.ReverseRAM
