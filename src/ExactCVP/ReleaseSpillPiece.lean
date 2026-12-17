import ExactCVP.ReleaseSpillCode

/-!
# Verification of one indirect transfer

The block certificate records the actual operand checks and the destination
of every instruction. Its composition rule follows the successive physical
memories, allowing each sub-block to have a smaller footprint.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {d : Direction} {h r : Reg} {p k : ℕ} {m u v : Memory}
  {os xs : Ops} {E F : Finset ℕ}

/-- A straight-line certificate with an arbitrary caller window. -/
structure Checked (W : Window) (os : Ops) (m u : Memory) (E : Finset ℕ) : Prop where
  safe : safeBlock W os m
  targets : writesIn E os m
  out : evalBlock os m = u

theorem Checked.frame (c : Checked W os m u E) : SameOutside E m u :=
  c.out ▸ evalBlock_frame c.targets

theorem Checked.enlarge (c : Checked W os m u E) (sub : E ⊆ F) :
    Checked W os m u F := by
  refine ⟨c.safe, ?_, c.out⟩
  have wr := c.targets
  clear c
  induction os generalizing m with
  | nil => trivial
  | cons op os ih => exact ⟨sub wr.1, ih wr.2⟩

theorem Checked.append (c : Checked W os m u E) (b : Checked W xs u v E) :
    Checked W (os ++ xs) m v E := by
  induction os generalizing m with
  | nil =>
    have eq : m = u := c.out
    exact eq.symm ▸ b
  | cons op os ih =>
    have t := ih (m := (op.lower bank 0).eval m false) ⟨c.safe.2.2, c.targets.2, c.out⟩
    exact ⟨⟨c.safe.1, c.safe.2.1, t.safe⟩, ⟨c.targets.1, t.targets⟩, t.out⟩

theorem Checked.exactRun (c : Checked W os m u E) :
    Edge.ExactRun W (block os) m u os.length E := by
  rw [← c.out]
  exact Edge.ExactRun.ofBlock os c.safe c.targets

/-- Even without a window, the pointer determines both possible write
addresses for the three instructions. -/
theorem piece_writes (ptr : m h.val = (p : ℤ)) (d : Direction) (r : Reg) (k : ℕ) :
    writesIn {(scratch h).val, dst d r (p+k)} (piece d h r k) m := by
  have addr : ((p : ℤ)+k).toNat = p+k := by omega
  cases d <;> simp [piece, transfer, dst, writesIn, Named.Op.lower, Op.eval,
    Op.writeAddress, Finsupp.update_apply, ptr_ne h, ptr, addr]

/-- One triple overwrites its temporary before reading it. Neither the old
temporary nor the old transfer destination enters the operand bound. -/
theorem piece_checked (high : 258 ≤ p) (room : p+k < W.hi) (ptr : m h.val = (p : ℤ))
    (ne : r.val ≠ (scratch h).val) (wide : bits (m (src d r (p+k))) ≤ W.width) :
    ∃ u, Checked W (piece d h r k) m u {(scratch h).val, dst d r (p+k)} ∧
      u (dst d r (p+k)) = m (src d r (p+k)) ∧ u (scratch h).val = ((p+k : ℕ) : ℤ) := by
  have hp := ptr_ne h
  have sep : p+k ≠ (scratch h).val := by omega
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (by omega)
  have wa : bits ((p : ℤ) + k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word room.le
  have addr : ((p : ℤ)+k).toNat = p+k := by omega
  have data := data_word (w := W) wide
  have safe : safeBlock W (piece d h r k) m := by
    cases d <;> simp only [src] at data <;>
      simp [piece, transfer, safeBlock, safeOp, Named.Op.lower, Op.instruction,
        Op.eval, operands, memoryAddresses, Finsupp.update_apply, hp, ptr, addr, ne,
        sep, wp, wk, wa, data] <;> omega
  refine ⟨_, ⟨safe, piece_writes ptr d r k, rfl⟩, ?_, ?_⟩ <;> cases d <;>
    simp [piece, transfer, dst, src, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, hp, ptr, addr, ne, ne.symm, sep, sep.symm]

#print axioms Checked.append
#print axioms piece_checked

end CVPRelease.Spill
