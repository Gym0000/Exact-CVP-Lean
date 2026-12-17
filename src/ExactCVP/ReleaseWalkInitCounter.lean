import ExactCVP.ReleaseWalkInitCode

/-!
# Exact counts for deterministic prefixes

The library's `Runs` allows a shorter trace. For composition with the random
segment we also keep the exact duration of the binary counter, including
the last failed test and both instructions of the exiting transfer.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

/-- A deterministic certificate before weakening the exact tick count. -/
def Exact (w : Window) (t : Text) (m : Memory) (k : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ u, Steps w t m u k ∧ post u ∧ SameOutside E m u ∧ PrefixIn t m k E

variable {w : Window} {m : Memory} {t v : Text} {k j : ℕ} {E : Finset ℕ}
  {post next : Memory → Prop} {ops : Ops}

theorem Exact.runs (ex : Exact w t m k E post) : Runs w t m k E post := by
  obtain ⟨u, steps, rest⟩ := ex
  exact ⟨u, k, steps, le_rfl, rest⟩

theorem Exact.block (ok : Pilot.B.DrawBlock w ops m E post) :
    Exact w (block ops) m ops.length E post :=
  ⟨_, Steps.block _ ok.safe, ok.result, evalBlock_frame ok.writes,
    prefixIn_block _ ok.safe ok.writes⟩

theorem Exact.seq (first : Exact w t m k E post)
    (second : ∀ u, SameOutside E m u → post u → Exact w v u j E next) :
    Exact w (.seq t v) m (k+j) E next := by
  obtain ⟨u, step, hu, fr, pre⟩ := first
  obtain ⟨z, step', hz, fr', pre'⟩ := second u fr hu
  refine ⟨z, step.seq step', hz, fr.trans fr', ?_⟩
  simpa only [Finset.union_self] using prefixIn_seq step pre pre'

theorem Exact.mono {D : Finset ℕ} (ex : Exact w t m k E post) (sub : E ⊆ D)
    (value : ∀ u, SameOutside E m u → post u → next u) : Exact w t m k D next := by
  obtain ⟨u, step, hu, fr, pre⟩ := ex
  exact ⟨u, step, value u fr hu, frame_mono fr sub, prefixIn_mono pre sub⟩

private theorem halve_block {x a : ℕ} (room : 256 < w.hi) (large : 2 ≤ (w.env 0).width)
    (fit : x.size + a ≤ (w.env 0).width) (hx : m 20 = (x : ℤ)) (ha : m 21 = (a : ℤ)) :
    Pilot.B.DrawBlock w Setup.halveOps m Setup.loopWrites
      (fun u => u 20 = ((x/2 : ℕ) : ℤ) ∧ u 21 = ((a+1 : ℕ) : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width := (show bits (1 : ℤ) ≤ 2 by decide).trans large
  have two : bits (2 : ℤ) ≤ (w.env 0).width := large
  have ax := Setup.size_self a
  constructor
  · simp [Setup.halveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, hx, ha, addressBits, FasterSVP.RAM.bitsN,
      one, two]
    omega
  · simp [Setup.halveOps, writesIn, Named.Op.lower, Op.writeAddress, Setup.loopWrites]
  · simp [Setup.halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hx, ha]

private theorem halve_exact {x a : ℕ} (room : 256 < w.hi) (large : 2 ≤ (w.env 0).width)
    (len : x.size = j) (fit : j + a ≤ (w.env 0).width)
    (hx : m 20 = (x : ℤ)) (ha : m 21 = (a : ℤ)) :
    Exact w (.whilePos r[20] (block Setup.halveOps)) m (j * 7 + 3) Setup.loopWrites
      (fun u => u 21 = ((j+a : ℕ) : ℤ)) := by
  have ctrl : ctl ∈ Setup.loopWrites := by decide
  have word : bits (m 20) ≤ (w.env 0).width := by rw [hx, Setup.bits_nat]; omega
  induction j generalizing m x a with
  | zero =>
    have off : ¬0 < m 20 := by rw [hx, Int.natCast_pos, ← Nat.size_pos, len]; omega
    refine ⟨_, Steps.whileDone off room word, ?_,
      (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, ha]
  | succ j ih =>
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have on : 0 < m 20 := hx.symm ▸ Int.natCast_pos.mpr pos
    have ok := halve_block room large (by omega : x.size + a ≤ _) hx ha
    obtain ⟨u, body, ⟨ux, ua⟩, fr, pre⟩ := Exact.block ok
    have small : (x/2).size = j := by have := Setup.size_half pos; omega
    have nextX : (u.update ctl 1) 20 = ((x/2 : ℕ) : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, ux]
    have nextA : (u.update ctl 1) 21 = ((a+1 : ℕ) : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, ua]
    obtain ⟨v, tail, value, fr', pre'⟩ := ih small (by omega) nextX nextA
      (by rw [nextX, Setup.bits_nat]; omega)
    rw [show (j+1)*7+3 = 1+Setup.halveOps.length+2+(j*7+3) by
      rw [show Setup.halveOps.length = 4 from rfl]; omega]
    exact ⟨v, Steps.whileMore on room word body tail,
      by rw [show j+1+a = j+(a+1) by omega]; exact value,
      (fr.update ctrl 1).trans fr', prefixIn_whileMore on ctrl body pre pre'⟩

/-- Exact version of the size counter on the same physical text. -/
theorem size_exact {n : ℕ} (room : 256 < w.hi) (large : 2 ≤ (w.env 0).width)
    (wide : n.size ≤ (w.env 0).width) (val : m 20 = (n : ℤ)) :
    Exact w Setup.sizeText m (1 + (n.size * 7 + 3)) Setup.loopWrites
      (fun u => u 21 = (n.size : ℤ)) := by
  have start : Exact w (.atom (.const r[21] 0)) m 1 Setup.loopWrites
      (fun u => u 20 = (n : ℤ) ∧ u 21 = 0) := by
    refine ⟨_, Steps.atom _ ?_ ?_, ?_, ?_, prefixIn_atom _ ?_⟩
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, show bits (0 : ℤ) = 0 from rfl]
      omega
    · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, val]
    · exact (SameOutside.refl _ _).update (by decide : 21 ∈ Setup.loopWrites) 0
    · simp [Named.Op.lower, Op.writeAddress, Setup.loopWrites]
  exact start.seq fun _ _ h => halve_exact (a := 0) room large rfl wide h.1 h.2

#print axioms size_exact

end CVPRelease.WalkInit
