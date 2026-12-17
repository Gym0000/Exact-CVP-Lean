import ExactCVP.ReleaseShiftBlockSizes

/-! # Physical height, including a completely zero encoded block -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m : Memory} {N w x y : ℕ} {r s : Fin 256}

theorem weaken {t : Text} {E F : Finset ℕ} {k : ℕ} {P : Memory → Prop}
    (sub : E ⊆ F) (h : Checked W t m k E P) : Checked W t m k F P :=
  h.mono sub le_rfl (fun _ _ v => v)

def moveOps (r s : Fin 256) : Ops := [.const r[22] 0, .add r s r[22]]

theorem move_run (room : 256 < W.hi) (ne : s.val ≠ 22)
    (v : m s.val = (x : ℤ)) (wx : x.size ≤ (W.env 0).width) :
    Checked W (block (moveOps r s)) m 2 {22, r.val} (fun u => u r.val = (x : ℤ)) := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have val : addressBits x ≤ (W.env 0).width := wx
  refine Checked.block (moveOps r s) ?_ ?_ ?_
  · have := r.isLt
    have := s.isLt
    simp [moveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ne, v, zero, val]
    omega
  · simp [moveOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [moveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ne, v]

def sizeFrom (s : Fin 256) : Text := .seq (block (moveOps r[20] s)) Setup.sizeText
def powTo (r : Fin 256) : Text := .seq Setup.powText (block (moveOps r r[21]))
def sizeCost (x : ℕ) : ℕ := 2 + (1 + (x.size * 7 + 3))
def powCost (x : ℕ) : ℕ := (1 + (x * 6 + 3)) + 2

theorem sizeFrom_run (b : Budget W w N) (ne : s.val ≠ 22)
    (v : m s.val = (x : ℤ)) (wx : x.size ≤ (W.env 0).width) :
    Checked W (sizeFrom s) m (sizeCost x) Setup.loopWrites (fun u => u 21 = (x.size : ℤ)) := by
  have first := move_run (r := r[20]) b.room ne v wx
  have sub : ({22,20} : Finset ℕ) ⊆ Setup.loopWrites := by decide
  exact (weaken sub first).seq_same fun _ _ h => size_checked b.room b.large wx h

theorem powTo_run (r : Fin 256) (b : Budget W w N)
    (v : m 20 = (x : ℤ)) (wx : x + 1 ≤ (W.env 0).width) :
    Checked W (powTo r) m (powCost x) (insert r.val Setup.loopWrites)
      (fun u => u r.val = ((2^x : ℕ) : ℤ)) := by
  have loop := pow_checked b.room b.large wx v
  refine (weaken (Finset.subset_insert r.val _) loop).seq_same (j := 2) ?_
  intro u _ h
  have sub : ({22, r.val} : Finset ℕ) ⊆ insert r.val Setup.loopWrites := by
    apply Finset.insert_subset
    · exact Finset.mem_insert_of_mem (by decide)
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  exact weaken sub (move_run (s := r[21]) b.room (by decide) h (by rwa [Nat.size_pow]))

theorem maxNat_run (b : Budget W w N) (ne : r.val ≠ 28)
    (a : m r.val = (x : ℤ)) (c : m s.val = (y : ℤ))
    (wx : x.size ≤ edgeWidth w N) (wy : y.size ≤ edgeWidth w N) :
    Checked W (maxText r s) m 9 (cmpWrites r) (fun u => u r.val = ((max x y : ℕ) : ℤ)) := by
  apply (max_run (a := r) (b := s) b.room ne a c wx wy (by have := b.spare; omega)).result
  intro _ _ v
  simpa using v

def heightText : Text :=
  .seq (sizeFrom r[35]) (.seq (.atom (.const r[240] 1)) (maxText r[240] r[21]))

def heightWrites : Finset ℕ := insert 240 Edge.controlWrites
def heightTicks (x : ℕ) : ℕ := sizeCost x + (1 + 9)

/-- The size counter returns zero on zero. Take a physical maximum with
one, precisely matching the library convention for log2 at zero. -/
theorem height_run (b : Budget W w N) (peak : m 35 = (x : ℤ)) (small : x.size ≤ edgeWidth w N) :
    Checked W heightText m (heightTicks x) heightWrites
      (fun u => u 240 = ((x.log2+1 : ℕ) : ℤ)) := by
  have room := b.room
  have fit := b.spare
  have val := sizeFrom_run (s := r[35]) b (by decide) peak (by omega)
  have sub : Setup.loopWrites ⊆ heightWrites := by decide
  refine (weaken sub val).seq_same (j := 1+9) ?_
  intro s _ h
  have one : Checked W (.atom (.const r[240] 1)) s 1 heightWrites
      (fun t => t 240 = (↑(1 : ℕ) : ℤ) ∧ t 21 = (x.size : ℤ)) := by
    apply Checked.atom
    · simp [Named.Op.lower]
    · have w1 : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ 2 by decide).trans b.large
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, w1]
      omega
    · exact show 240 ∈ heightWrites by decide
    · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, h]
  refine one.seq_same (j := 9) ?_
  rintro t _ ⟨a,c⟩
  have cmp := maxNat_run (r := r[240]) (s := r[21]) b (by decide) a c
    (by change 1 ≤ _; unfold edgeWidth; omega) ((Setup.size_self _).trans small)
  rw [height_eq] at cmp
  exact weaken (by decide) cmp

#print axioms heightText
#print axioms height_run

end CVPRelease.ShiftBlock
