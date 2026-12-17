import ExactCVP.ReleaseAluCost

/-!
# Relocating the two sources and preparing the journal write

The three-instruction reads are completed in order, using the same guest
image throughout. The physical ALU instruction reads registers 226 and 227
before the destination address is constructed.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Address

variable {H : Program} {pc F d a b : ℕ} {m g : Memory} {xs : List ℕ}

/-- The first nine instructions are exactly the prefix of the compiler's binary body. -/
theorem binary_layout (op : Kind) (d a b : ℕ) :
    Compile.binary d a b (op.instr 224 226 227) =
      readDirect 226 a ++ readDirect 227 b ++ [op.instr 224 226 227] ++ directDest d ++
        logWrite := rfl

theorem block_layout (op : Kind) (base : ℕ) (G : Program) (i d a b : ℕ) :
    Compile.block base G i (op.instr d a b) =
      Compile.binary d a b (op.instr 224 226 227) ++ [Compile.nop] := by
  cases op <;> rfl

/-- The fixed physical arithmetic instruction with its own incoming operand values. -/
theorem physical_returns (op : Kind) (fetch : H[pc]? = some (op.instr 224 226 227))
    (m : Memory) :
    Returns H pc m (pc + 1) (m.update 224 (op.eval (m 226) (m 227))) 1
      (25 + op.work (m 226) (m 227)) {224} := by
  have spec := op.spec m 224 226 227
  have h := Returns.one (m := m) (E := {224}) fetch spec.active spec.deterministic
    (by simp) (by simp [spec.target])
  rw [spec.exec, op.cost] at h
  exact h

/-- Memory exactly at the first store, retaining both operands in the scratch bank. -/
noncomputable def prepared (op : Kind) (m : Memory) (F d a b : ℕ) (x y : ℤ) : Memory :=
  let left := readMem m F 226 a x
  let right := readMem left F 227 b y
  (right.update 224 (op.eval x y)).update 223 (data F d)

theorem prepared_inputs (op : Kind) (m : Memory) (F d a b : ℕ) (x y : ℤ) :
    prepared op m F d a b x y 223 = data F d ∧
    prepared op m F d a b x y 224 = op.eval x y := by
  simp [prepared, Finsupp.update_apply]

/-- All writes before the first store are to these five physical registers. -/
def prepareWrites : Finset ℕ := {223, 224, 225, 226, 227}

theorem prepare_returns (op : Kind)
    (placed : Placed H pc (readDirect 226 a ++ readDirect 227 b ++
      [op.instr 224 226 227] ++ directDest d))
    (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    Returns H pc m (pc + 9) (prepared op m F d a b (g a) (g b)) 9
      (op.prepareCost F d a b (g a) (g b)) prepareWrites := by
  have calcCode := placed_left placed
  have reads := placed_left calcCode
  have left := readDirect_returns (placed_left reads) (Or.inl rfl) hf base im
  have right := readDirect_returns (pc := pc + 3) (placed_right reads)
    (Or.inr (Or.inl rfl)) hf ((left.unchanged 220 (by decide)).trans base) (left.image hf im)
  have pair := left.seq right
  have fetch : H[pc + 6]? = some (op.instr 224 226 227) :=
    placed_right calcCode 0 (by simp)
  have alu := physical_returns op fetch (readMem (readMem m F 226 a (g a)) F 227 b (g b))
  have saved : readMem (readMem m F 226 a (g a)) F 227 b (g b) 226 = g a := by
    simp [readMem, Finsupp.update_apply]
  have second : readMem (readMem m F 226 a (g a)) F 227 b (g b) 227 = g b := by
    simp [readMem, Finsupp.update_apply]
  rw [saved, second] at alu
  have result := pair.seq alu
  have dest := directDest_returns (pc := pc + 7) (placed_right placed)
    ((result.unchanged 220 (by decide)).trans base)
  have path := result.seq dest
  have writes : (({225, 226} : Finset ℕ) ∪ {225, 227}) ∪ {224} ∪ {223} = prepareWrites :=
    by decide
  rw [writes] at path
  exact path

end CVPRelease.Alu
