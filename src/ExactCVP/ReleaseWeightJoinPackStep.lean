import ExactCVP.ReleaseWeightJoinLayout

/-! # One physical load and two physical stores per child -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

variable {W : Window} {s u : Memory} {o N j : ℕ} {D : ℤ} {v : Fin N → Fraction}

structure Located (o N j : ℕ) (s : Memory) : Prop where
  left : s 30 = (j : ℤ)
  src : s 27 = ((o+j : ℕ) : ℤ)
  num : s 28 = ((pairs o N+2*j : ℕ) : ℤ)
  den : s 29 = ((pairs o N+2*j+1 : ℕ) : ℤ)

theorem locate_run (a : Area W o N) (hj : j < N)
    (src : s 216 = (o : ℤ)) (dst : s 220 = (pairs o N : ℤ))
    (one : s 25 = 1) (left : s 30 = ((j+1 : ℕ) : ℤ)) :
    Runs W locate s 5 locateWrites (Located o N j) := by
  have room := a.room
  have top := a.fit
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wo : addressBits o ≤ (W.env 0).width := address_word (by omega)
  have wd : addressBits (pairs o N) ≤ (W.env 0).width :=
    address_word (by omega)
  have wj : addressBits j ≤ (W.env 0).width := address_word (by omega)
  have wc : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := j+1) (by omega)
  have ww : bits ((j : ℤ)+j) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := j+j) (by omega)
  have wp : bits ((pairs o N : ℤ)+(j+j : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := pairs o N+(j+j)) (by unfold pairs; omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      src, dst, one, left, wo, wd, wj, wc, ww, wp]
    omega
  · simp [writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, locateWrites]
  · constructor <;> simp [evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, src, dst, one, left, two_mul]

def pairWrites (p : ℕ) : Finset ℕ := {20, p, p+1}

/-- A local write frame protects every other pair, including the next one. -/
theorem transfer_run {p q : ℕ} {x y : ℤ}
    (room : 256 < W.hi) (high : 258 ≤ p) (top : p+1 < W.hi) (input : q < W.hi)
    (src : s 27 = (q : ℤ)) (num : s 28 = (p : ℤ)) (den : s 29 = ((p+1 : ℕ) : ℤ))
    (read : s q = x) (square : s 26 = y)
    (wx : bits x ≤ (W.env 0).width) (wy : bits y ≤ (W.env 0).width) :
    Runs W transferPair s 3 (pairWrites p) (fun u => u p = x ∧ u (p+1) = y) := by
  let E := pairWrites p
  have load := Build.load_run (m := s) r[20] r[27] q room (E := E)
    (by simp [E, pairWrites]) src input (read.symm ▸ wx)
  change Build.Trace W E _ s (s.update 20 (s q)) 1 at load
  rw [read] at load
  let t := s.update 20 x
  have store := Build.store_run (m := t) r[28] r[20] p room (E := E)
    (by simp [E, pairWrites]) (by simpa [t, Finsupp.update_apply] using num)
    (by omega) (by simpa [t] using wx)
  change Build.Trace W E _ t (t.update p (t 20)) 1 at store
  have tx : t 20 = x := by simp [t]
  rw [tx] at store
  let z := t.update p x
  have zy : z 26 = y := by
    simp [z, t, Finsupp.update_apply, show 26 ≠ p by omega, square]
  have zp : z 29 = ((p+1 : ℕ) : ℤ) := by
    simp [z, t, Finsupp.update_apply, show 29 ≠ p by omega, den]
  have last := Build.store_run (m := z) r[29] r[26] (p+1) room (E := E)
    (by simp [E, pairWrites]) zp top (zy.symm ▸ wy)
  change Build.Trace W E _ z (z.update (p+1) (z 26)) 1 at last
  rw [zy] at last
  have tr := load.seq (store.seq last)
  exact ⟨_, _, tr.steps, le_rfl, by simp [z, Finsupp.update_apply], tr.frame, tr.writes⟩

/-- The untouched input array is available for every subsequent load. -/
def Raw (o : ℕ) (v : Fin N → Fraction) (s : Memory) : Prop :=
  ∀ i : Fin N, s (o+i.val) = (v i).num

/-- The suffix starting at j has been packed. -/
def Packed (o : ℕ) (v : Fin N → Fraction) (j : ℕ) (s : Memory) : Prop :=
  ∀ i : Fin N, j ≤ i.val →
    s (pairs o N+2*i.val) = (v i).num ∧ s (pairs o N+2*i.val+1) = ((v i).den : ℤ)

structure Packing (o : ℕ) (D : ℤ) (v : Fin N → Fraction) (j : ℕ) (s : Memory) : Prop where
  src : s 216 = (o : ℤ)
  dst : s 220 = (pairs o N : ℤ)
  one : s 25 = 1
  square : s 26 = D*D
  left : s 30 = (j : ℤ)
  raw : Raw o v s
  done : Packed o v j s

theorem Packing.advance (a : Area W o N) (inv : Packing o D v (j+1) s)
    (fr : SameOutside (loopWrites o N) s u) (left : u 30 = (j : ℤ)) (done : Packed o v j u) :
    Packing o D v j u := by
  have := a.high
  have same (k : ℕ) (ok : k = 216 ∨ k = 220 ∨ k = 25 ∨ k = 26 ∨ o ≤ k ∧ k < o+N) :
      u k = s k := fr k (by rw [mem_loopWrites]; unfold pairs; omega)
  exact ⟨(same 216 (by simp)).trans inv.src, (same 220 (by simp)).trans inv.dst,
    (same 25 (by simp)).trans inv.one, (same 26 (by simp)).trans inv.square,
    left, fun i => (same _ (by omega)).trans (inv.raw i), done⟩

theorem Packing.control (a : Area W o N) (inv : Packing o D v j s) :
    Packing o D v j (s.update ctl 1) := by
  have high := a.high
  have eq : ctl = 256 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply, eq, inv.src]
  · simp [Finsupp.update_apply, eq, inv.dst]
  · simp [Finsupp.update_apply, eq, inv.one]
  · simp [Finsupp.update_apply, eq, inv.square]
  · simp [Finsupp.update_apply, eq, inv.left]
  · intro i
    simp [Finsupp.update_apply, eq, show o+i.val ≠ 256 by omega, inv.raw i]
  · intro i hi
    have lo : 258 ≤ pairs o N := by unfold pairs; omega
    simp only [Finsupp.update_apply, eq, ite_eq_right (show pairs o N+2*i.val ≠ 256 by omega),
      ite_eq_right (show pairs o N+2*i.val+1 ≠ 256 by omega)]
    exact inv.done i hi

#print axioms locate_run
#print axioms transfer_run
#print axioms Packing.advance
#print axioms Packing.control
end CVPRelease.WeightJoin
