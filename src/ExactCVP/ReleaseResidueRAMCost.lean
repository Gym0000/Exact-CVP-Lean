import ExactCVP.ReleaseResidueRAMTrace

/-! Explicit polynomial bounds in the public sizes and bit lengths of addresses. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned relocate PriceTrace)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

def addressCap (n H src dst pc : ℕ) :=
  (src.log2+1) + (dst.log2+1) + (pc.log2+1) + n*(H+17) + n + 7

def operandCap (n H src dst : ℕ) :=
  n*(H+17) + (H+17) + 1 + addressCap n H src dst 0 + 2

def timeCap (n H src dst pc : ℕ) :=
  let a := addressCap n H src dst pc
  (1 + 3*a + Nat.pow (n*(H+17) + (H+17) + 1 + a + 3) 2) * budget n H

private theorem sum_bits (a b : ℕ) : (a+b).size ≤ a.size + b + 1 := by
  have ha := Nat.size_le.mp (Nat.le_add_right a.size b)
  have hb := Nat.size_le.mp ((Setup.size_self b).trans (Nat.le_add_left b a.size))
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

theorem address_bound (n H src dst pc : ℕ) :
    (max (window n H src dst).hi (pc+59)).size ≤ addressCap n H src dst pc := by
  have a := sum_bits src (n*(H+17))
  have b := sum_bits dst n
  have c : (pc+59).size ≤ pc.size + 7 := by
    have hp := Nat.size_le.mp (Nat.le_add_right pc.size 6)
    have hc := Nat.size_le.mp ((show (59 : ℕ).size ≤ 6 by decide).trans (Nat.le_add_left 6 pc.size))
    apply Nat.size_le.mpr
    rw [show pc.size + 7 = pc.size + 6 + 1 by omega, pow_succ]
    omega
  have len (a : ℕ) : a.size ≤ a.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  have := len pc
  have := len src
  have := len dst
  unfold addressCap window
  dsimp only
  have pick (x y : ℕ) : max x y = x ∨ max x y = y :=
    (le_total y x).imp max_eq_left max_eq_right
  rcases pick (max (src+n*(H+17)) (dst+n)) (pc+59) with h | h <;> rw [h]
  · rcases pick (src+n*(H+17)) (dst+n) with h | h <;> rw [h] <;> omega
  · omega

theorem width_bound (n H src dst : ℕ) :
    dataWidth (window n H src dst) ≤ operandCap n H src dst := by
  apply Nat.add_le_add_right
  exact Nat.add_le_add_left ((Nat.size_le_size (le_max_left ..)).trans
    (address_bound n H src dst 0)) _

theorem cost_bound (n H src dst pc : ℕ) :
    (window n H src dst).unit (pc+59) * budget n H ≤ timeCap n H src dst pc := by
  have ha := address_bound n H src dst pc
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _
  · apply Nat.pow_le_pow_left
    exact Nat.add_le_add_right (Nat.add_le_add_left ha _) 3

/-- Actual time, including absolute branch targets and the final transfer.
The bound requires no restriction on incoming time or old peak. -/
theorem Execution.charge (f : Execution w P s z p src dst x) :
    (∃ q ops, Trace P s z (ticks p x) w.hi (dataWidth w) q ops ∧
      z.time = s.time + ∑ j ∈ Finset.range (ticks p x),
        LinftySVP.Algorithm.instructionCost (q j).mem (ops j)) ∧
    z.time ≤ s.time + w.unit (s.pc+59) * ticks p x ∧
    z.time ≤ s.time + w.unit (s.pc+59) * budget n H := by
  obtain ⟨q, ops, tr⟩ := f.priced
  exact ⟨⟨q, ops, tr, tr.toPriceTrace.time⟩, (f.span (s.pc+59) le_rfl).time,
    (f.toPlaced.charged (L := s.pc+59) le_rfl).2⟩

theorem Execution.resources (f : Execution w P s z p src dst x)
    {C : ℕ} (cap : w.unit (s.pc+59) * budget n H ≤ C) :
    TapeRAM.PrefixSafe P s (ticks p x) C (writes dst n) := by
  intro j hj v hv
  obtain ⟨q, ops, tr⟩ := f.priced
  rw [tr.path j hj] at hv
  obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
  have live : (q j).halted = false := by
    rcases hj.eq_or_lt with rfl | h
    · rw [tr.finish]; exact f.live
    · exact (tr.paid j h).1
  have tail : z ∈ (LinftySVP.Algorithm.run P (ticks p x-j) (q j)).support := by
    have h := f.toPlaced.returned
    rw [← Nat.add_sub_of_le hj, LinftySVP.Algorithm.run_add, tr.path j hj, PMF.pure_bind] at h
    rw [h]
    simp
  have time := (FasterSVP.RAM.run_mono _ _ _ _ tail).1.trans
    (f.charge.2.2.trans (Nat.add_le_add_left cap _))
  have growth := TapeRAM.run_growth (tr.toPriceTrace.support hj)
  have space : TapeRAM.baseline (q j) ≤ TapeRAM.baseline s + 2*C := by omega
  exact ⟨live, f.toPlaced.during hj (tr.toPriceTrace.support hj), time,
    (le_max_left ..).trans space, (le_max_right ..).trans space⟩

#print axioms addressCap
#print axioms operandCap
#print axioms timeCap
#print axioms cost_bound
#print axioms Execution.charge
#print axioms Execution.resources

end CVPRelease.ResidueRAM
