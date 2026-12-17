import ExactCVP.ReleaseCleanSetupBoundary

/-! # Sparse preservation, peak and reuse of the returned frontier -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem Placed.supported (p : Placed L D A t X V xs P s z k) : z ∈ (execute P k s).support := by
  rw [p.phase.path.path]
  simp

/-- All three dictionaries retain every unobserved cell, even during
initialization and even if the old contents have arbitrarily large width. -/
theorem Placed.sparse (p : Placed L D A t X V xs P s z k) {j : ℕ} {b : CPU}
    (le : j ≤ k) (hb : b ∈ (execute P j s).support)
    (r : ℕ) (lt : r < 2^n) (absent : ∀ i, ParityKeys.keys xs i ≠ r) :
    let B := (bases D xs.length n).work
    b.mem (B.last+r) = s.mem (B.last+r) ∧
    b.mem (B.winner+r) = s.mem (B.winner+r) ∧ b.mem (B.best+r) = s.mem (B.best+r) := by
  let d := limited D xs.length
  have l := p.high.limitedHigh.layout (W := arena D xs.length m n s.mem) le_rfl
  have hs := p.input.fits.scores (CleanJoint.score_width (W := arena D xs.length m n s.mem)
    (c := params d xs.length n) width_joint)
  have f := p.phase.path.prefixFrame j le b hb
  rw [writes, exactWrites, CleanJoint.writes_eq] at f
  obtain ⟨a, gate, rest⟩ := ParityKeys.split_frame f
  obtain ⟨y, init, joint⟩ := ParityKeys.split_frame rest
  obtain ⟨c, rep, trim⟩ := ParityKeys.split_frame joint
  obtain ⟨last, winner, best⟩ := (Represent.sparse_frame l.original hs rep).absent r lt absent
  have keep (i : ℕ) (mem : i ∈ WinnerRAM.buffers (bases D xs.length n).work xs.length (2^n))
      (eq : c i = y i) : b.mem i = s.mem i := by
    have high := l.original.parity.win.high mem
    have same := CleanJoint.keep_earlier l (Represent.ids_le xs)
      (CleanJoint.winner_count (c := params d xs.length n) p.scale xs) trim i
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ mem)))
    exact same.trans (eq.trans ((init i (setup_away (.inl high))).trans (gate i (limit_away high))))
  exact ⟨keep _ (by rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables]; omega) last,
    keep _ (by rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables]; omega) winner,
    keep _ (by rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables]; omega) best⟩

theorem Placed.peak (p : Placed L D A t X V xs P s z k)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    LinftySVP.Algorithm.WellFormed z ∧
      z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem) + 2*(z.time-s.time) := by
  have pos : 0 < k := by
    by_contra! h
    have law := p.phase.path.path
    rw [show k = 0 by omega] at law
    have eq : s = z := Correction.pure_eq law
    have pc : z.pc = s.pc+381 := p.phase.path.pc
    rw [eq] at pc
    omega
  have first : P[s.pc]? = some (.const 23 1) :=
    code 0 (by rw [program_length]; decide)
  exact Correction.peak_of_first p.phase.path.path pos live first (by simp) (by simp)

/-- The next layout uses the two published pointers. This is a view of
the result, with no modification to the returned state. -/
def following (D : Descriptor) (v : Mem) : Descriptor :=
  {D with source := (v 218).toNat, free := (v 248).toNat}

theorem output_le (scale : Scaled A t D.e X V) (xs : List (Coeff n)) :
    (answer D A t xs).length ≤ xs.length := by
  unfold answer CleanList.checked
  split
  · exact raw_le scale xs
  · exact Nat.zero_le _

theorem Placed.reuse (p : Placed L D A t X V xs P s z k) :
    let d := following D z.mem
    let ys := answer D A t xs
    (z.mem 41).toNat = ys.length ∧ High d ys.length m n ∧
      Edge.TableAt z.mem d.matrix X ∧ Edge.RowAt z.mem d.target V ∧
      Edge.TableAt z.mem d.source ys.get ∧
      (∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i, d.free ≤ i → b.mem i = s.mem i) := by
  have hx := p.high.xEnd
  have hv := p.high.vEnd
  have high := p.high.start
  have old := p.resident le_rfl p.supported
  have start : D.free ≤ dst D xs.length n := by
    simp only [dst, params, bases, Nat.add_assoc]
    exact Nat.le_add_right ..
  have len := Nat.mul_le_mul_right n (output_le p.scale xs)
  dsimp only [following]
  rw [p.out.count, p.out.address, p.out.next, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨rfl, ⟨p.high.xHigh, p.high.vHigh, ?_, ?_, ?_, ?_⟩, old.1, old.2.1, p.out.dense, ?_⟩
  · exact high.trans start
  · exact hx.trans (start.trans (Nat.le_add_right ..))
  · exact hv.trans (start.trans (Nat.le_add_right ..))
  · exact Nat.add_le_add_left len _
  · intro j hj b hb i hi
    exact p.outside hj hb i (by unfold nextFree at hi; omega) (.inr hi)

#print axioms Placed.sparse
#print axioms Placed.peak
#print axioms Placed.reuse

end CVPRelease.CleanSetup
