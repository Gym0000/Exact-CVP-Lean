import ExactCVP.ReleasePickScanLoop

/-! # Deriving both threshold pairs with resident dyadic powers -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Random (bits_mul_le)
variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem powers_fit (hN : bits (Pick.N n : ℤ) ≤ H) :
    let z := (Pick.N n : ℤ)
    bits (z*z) ≤ 2*H ∧ bits (fourth n) ≤ 4*H ∧
    bits (fourth n * fourth n) ≤ 8*H := by
  intro z
  have sq := bits_mul_le z z
  have next := bits_mul_le (z*z) (z*z)
  have last := bits_mul_le (fourth n) (fourth n)
  change bits (fourth n) ≤ _ at next
  change bits z ≤ H at hN
  omega

theorem thresholds_fit (fit : pairBits a p n i ≤ H) :
    scanBits a 1 (lower p n i) ≤ 9*H ∧ scanBits a n (upper p n i) ≤ 9*H := by
  obtain ⟨⟨field, rank⟩, hN, hp⟩ := pair_le.mp fit
  obtain ⟨⟨hn, hd⟩, all⟩ := fields_le.mp field
  obtain ⟨_, h4, h8⟩ := powers_fit hN
  have hnR := bits_mul_le p.num (power n i)
  have hu := bits_mul_le (p.num * power n i) (fourth n)
  have hl := bits_mul_le p.den (fourth n * fourth n)
  have one : 1 ≤ H := (Nat.size_pos.mpr (Pick.N_pos n)).trans_le hN
  have fields (j : Fin m) : bits (a j).num ≤ 9*H ∧ bits (a j).den ≤ 9*H :=
    ⟨(all j).1.trans (by omega), (all j).2.trans (by omega)⟩
  rw [scan_le, scan_le]
  refine ⟨⟨⟨?_, fields⟩, ?_⟩, ⟨⟨?_, fields⟩, rank.trans (by omega)⟩⟩
  · dsimp only [lower]
    omega
  · exact one.trans (by omega)
  · dsimp only [upper]
    omega

/-- N², N⁴ and N⁸ by squaring, followed by the two products for r².
The first scan will leave N⁴ and the scaled numerator intact. -/
theorem lower_run (l : Layout W d m (pairWidth H)) (fit : pairBits a p n i ≤ H)
    (sep : Apart d m pairWrites) (h : PairInput a d p n i u) :
    Runs W (block lowerOps) u 6 pairWrites (fun v =>
      Input a d 1 (lower p n i) v ∧ v 35 = fourth n) := by
  have wr : writesIn pairWrites lowerOps u := by
    simp [lowerOps, writesIn, Named.Op.lower, writeAddress, mem_pair]
  refine Runs.block lowerOps ?_ wr
    ⟨⟨h.toResident.frame sep (Finset.Subset.refl _) (evalBlock_frame wr), ?_, ?_, ?_⟩, ?_⟩
  · have room := l.room
    have wide := l.word
    unfold pairWidth scanWidth at wide
    obtain ⟨⟨field, _⟩, hN, hp⟩ := pair_le.mp fit
    obtain ⟨⟨hn, hd⟩, _⟩ := fields_le.mp field
    obtain ⟨h2, h4, h8⟩ := powers_fit hN
    dsimp only [fourth] at h4 h8
    simp at hN hp
    simp [lowerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.dyadic, h.pow, h.vn, h.vd]
    omega
  all_goals simp [lowerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.dyadic, h.pow, h.vn, h.vd, lower, fourth]

/-- Saving the lower cut and setting up w² and budget n. -/
theorem upper_run (l : Layout W d m (pairWidth H)) (fit : pairBits a p n i ≤ H)
    (sep : Apart d m pairWrites) (h : PairInput a d p n i u)
    (lo : Fin (m+1)) (cut : u 20 = (lo.val : ℤ))
    (num : u 31 = (lower p n i).num) (four : u 35 = fourth n) :
    Runs W (block upperOps) u 5 pairWrites (fun v =>
      Input a d n (upper p n i) v ∧ v 33 = (lo.val : ℤ)) := by
  have wr : writesIn pairWrites upperOps u := by
    simp [upperOps, writesIn, Named.Op.lower, writeAddress, mem_pair]
  refine Runs.block upperOps ?_ wr
    ⟨⟨h.toResident.frame sep (Finset.Subset.refl _) (evalBlock_frame wr), ?_, ?_, ?_⟩, ?_⟩
  · have room := l.room
    have wide := l.word
    unfold pairWidth scanWidth at wide
    have cnt := CenterRAM.addrWord ((Nat.le_of_lt_succ lo.isLt).trans l.len)
    obtain ⟨⟨field, rank⟩, hN, hp⟩ := pair_le.mp fit
    obtain ⟨⟨hn, hd⟩, _⟩ := fields_le.mp field
    have h4 := (powers_fit hN).2.1
    have prod := bits_mul_le p.num (power n i)
    simp at rank
    simp [upperOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rank, h.vd, num, four, cut, lower]
    omega
  all_goals simp [upperOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.rank, h.vd, num, four, cut, upper, lower]

#print axioms thresholds_fit
#print axioms lower_run
#print axioms upper_run

end CVPRelease.PickScan
