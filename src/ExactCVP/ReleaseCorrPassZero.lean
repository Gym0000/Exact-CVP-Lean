import ExactCVP.ReleaseCorrPassCode

/-! # A postcondition of the released zero initializer used by the adapter -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Correction (count)
open Edge (ExactRun)
open CorrInit (Config Installed Raw Region Cursors Filling clearOps clearText rowOps
  rowWrites mem_rowWrites scratch mem_scratch zeroText zeroTicks zeroWrites replaceTicks)

variable {m n N : ℕ} {p : Config} {u v : Memory} {B : Basis m n}
  {t : Fin m → ℚ} {us : List (Coeff n)} {c : Coeff n}

/-- Keep the source cursor in the countdown invariant all the way through
the final guard. For a zero-length point only the guard runs after the prologue. -/
theorem clear_cursor (h : Installed p B t c us u) :
    ∃ v, ExactRun (p.window m) clearText u v (replaceTicks n)
      (rowWrites (p.cp (count us) n) n) ∧ Installed p B t 0 us v ∧ v 11 = 0 := by
  let W := p.window m
  let dst := p.cp (count us) n
  let E := rowWrites dst n
  have b := h.space.bounds
  have lo : 256 < dst := by unfold dst; omega
  have hi : dst+n ≤ W.hi := b.2.2.1.trans ((Nat.le_add_right _ n).trans
    (b.2.2.2.le.trans h.space.limit.2.1))
  have reg : Region W false 0 dst n := ⟨lo, hi, by omega, by simp⟩
  have dim : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have dest : addressBits dst ≤ (W.env 0).width := address_word (i := dst) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have cols := h.ready.input.source.header.cols
  have ptr : u 24 = ↑dst := h.ready.input.source.pointAddr
  have safe : safeBlock W clearOps u := by
    simp [clearOps, safeBlock, safeOp, lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cols, ptr]
    omega
  have wr : writesIn scratch clearOps u := by
    simp [clearOps, writesIn, lower, Op.writeAddress, mem_scratch]
  have first := (ExactRun.ofBlock clearOps safe wr).enlarge
    (show scratch ⊆ E from Finset.subset_union_left)
  have cur : Cursors 0 dst n (evalBlock clearOps u) := by
    constructor <;> simp [clearOps, evalBlock, lower, Op.eval, Finsupp.update_apply, cols, ptr]
  let I := Filling false 0 dst (0 : Coeff n)
  have start : I n (evalBlock clearOps u) := ⟨cur, fun _ => rfl, fun i hi => by omega⟩
  have ctrl : ctl ∈ E := mem_rowWrites.mpr (.inl (.inr rfl))
  have room : ctl < W.hi := lo.trans_le ((Nat.le_add_right ..).trans hi)
  obtain ⟨v, path, post, _⟩ := ExactRun.countdown (r := 9) (b := block (rowOps false))
    (I := I) (ticks := 5) room ctrl (by omega : n ≤ W.hi) (fun _ _ inv => inv.cur.left)
    (fun _ _ inv => inv.control reg) (fun _ _ lt inv => inv.step reg (fun _ => zero) lt) start
  exact ⟨v, first.seq path, h.update (first.frame.trans path.frame)
    (fun i => post.done i (Nat.zero_le _)), post.cur.fromAddr⟩

/-- Strengthening the postcondition requires no change to the 58 instructions.
The first stage may see any signed vector in the old current buffer. -/
theorem zero_cursor (h : Raw p B t us u) :
    ∃ v, ExactRun (p.window m) zeroText u v (zeroTicks n) (zeroWrites p (count us) n) ∧
      Installed p B t 0 us v ∧ v 11 = 0 := by
  obtain ⟨_, first, installed⟩ := (CorrInit.init_exact h.entry).1
  obtain ⟨v, last, out, cursor⟩ := clear_cursor installed
  exact ⟨v, (first.enlarge Finset.subset_union_left).seq
    (last.enlarge Finset.subset_union_right), out, cursor⟩

/-- Extra width for the row count only. This does not change the address range. -/
def prepWindow (p : Config) (m N : ℕ) : Window :=
  { p.window m with width := N.size }

theorem widen_zero (r : ExactRun (p.window m) zeroText u v (zeroTicks n)
    (zeroWrites p (count us) n)) (N : ℕ) :
    ExactRun (prepWindow p m N) zeroText u v (zeroTicks n) (zeroWrites p (count us) n) := by
  refine ⟨?_, r.frame, r.writes⟩
  intro s hs
  obtain ⟨z, mem, pc, live, spans⟩ := r.steps s hs
  refine ⟨z, mem, pc, live, ?_⟩
  intro P on place L le
  have span := spans P on place L le
  have wider : ((p.window m).env L).width ≤ ((prepWindow p m N).env L).width :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le N.size) _) _
  refine ⟨span.run, span.prefix.mono le_rfl wider, span.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)⟩
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right wider 1) 2) _

#print axioms clear_cursor
#print axioms zero_cursor
#print axioms widen_zero

end CVPRelease.CorrPass
