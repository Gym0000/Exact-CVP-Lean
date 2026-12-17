import ExactCVP.ReleaseQueryRAMAccess

/-! # Signed multiply-accumulate and the physical gcd reduction -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

variable {x y : Vec n} {b : ℕ} {a : ℤ}

theorem dot_exact (lay : Stride W p q n) (src : Sources p q x y s)
    (start : Edge.Live s n 0) (hx : Edge.Fits w x) (hy : Edge.Fits w y)
    (hw : MatVec.sumWidth w n ≤ (W.env 0).width) :
    ∃ u, ExactRun W dotText s u (dotTicks n) Edge.edgeWrites ∧ u 22 = dotProduct x y := by
  have room := lay.leftHigh.trans_le ((Nat.le_add_right ..).trans lay.leftEnd)
  have init : Scan p q x y n s := ⟨src, by rw [MatVec.partial_start]; exact start⟩
  obtain ⟨u, path, done, _⟩ := ExactRun.countdown (r := 21) (I := Scan p q x y)
    room (by decide) ((Nat.le_add_left ..).trans lay.leftEnd)
    (fun _ _ h => h.live.count) (fun _ _ h => h.control lay)
    (fun j _ hj h => (access_round ⟨j,hj⟩ lay h hx hy hw).1) init
  exact ⟨u, path, done.live.acc.trans (MatVec.partial_end ..)⟩

theorem copy_exact (room : 256 < W.hi) (one : s 236 = 1) (acc : s 22 = a)
    (den : s 235 = e) (ha : bits a ≤ (W.env 0).width) (he : bits e ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block copyOps) s u 2 temps ∧ u 20 = a ∧ u 21 = e := by
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W copyOps s := by
    simp [copyOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, one, acc, den, ha, he]
    omega
  have wr : writesIn temps copyOps s := by
    simp [copyOps, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock copyOps safe wr, ?_, ?_⟩ <;>
    simp [copyOps, evalBlock, lower, eval, Finsupp.update_apply, one, acc, den]

/-- Move both operands and run the library normalizer, including orientation,
Euclidean iterations and exact divisions. -/
theorem reduce_run (room : 256 < W.hi) (one : s 236 = 1) (acc : s 22 = a)
    (den : s 235 = e) (ha : bits a ≤ b) (he : bits e ≤ b) (hb : 1 ≤ b)
    (hw : b ≤ (W.env 0).width) :
    Runs W reduceText s (reduceTicks b) temps (fun u =>
      u 20 = ((a : ℚ) / (e : ℚ)).num ∧ u 21 = (((a : ℚ) / (e : ℚ)).den : ℤ) ∧
      bits (u 20) ≤ b ∧ bits (u 21) ≤ b) := by
  obtain ⟨v, copy, num, denom⟩ := copy_exact room one acc den (ha.trans hw) (he.trans hw)
  obtain ⟨u, l, trace, cost, out⟩ := Scalar.normCore_run a e b num denom room ha he hb hw
  have path := copy.seq (show ExactRun W Scalar.normCore v u l temps from
    ⟨trace.steps, trace.frame, trace.prefixIn⟩)
  exact ⟨u, _, path.steps, Nat.add_le_add_left cost 2, out, path.frame, path.writes⟩

#print axioms dot_exact
#print axioms reduce_run

end CVPRelease.QueryRAM
