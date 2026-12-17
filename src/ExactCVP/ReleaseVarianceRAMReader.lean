import ExactCVP.ReleaseVarianceRAMRuns

/-! # The reader width and the physical reverse-sampler header -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open IntegerReverse (tapeBits)
open CVP.BinaryFiber RationalChart LevelReuse

variable {D d r k J p H : ℕ} {W : Window} {m u : Memory} {a : Bases}
  {B : Spec.Basis D (15*d+r)} {M : Maps (15*d) r} {t : Fin D → ℚ}
  {hk : k ≤ 15*d+r} {Q : ℚ} {b : ReverseRAM.Bases}

/-- Neither the diagonal data nor the width budget varies with the binary map. -/
theorem fields_independent (C : Cache (15*d+r)) (M N : Maps (15*d) r) (J : ℕ)
    (hk : k ≤ 15*d+r) (Q : ℚ) : fields C M J hk Q = fields C N J hk Q := by
  simp only [fields, Shear.T_diag]

theorem prepared_positive (full : LinearIndependent ℚ B.col) (M : Maps (15*d) r)
    (J : ℕ) (hk : k ≤ 15*d+r) (Q : ℚ) (t : Fin D → ℚ) (i : Fin k) :
    let x := fields (prepare B t) M J hk Q
    0 < x.D ∧ 0 < x.d i ∧ 0 < x.e i ∧ 0 < x.delta i ∧ 0 < x.den i := by
  intro x
  obtain ⟨hD, hd, he, _⟩ := LevelReuse.raw t full (i.castLE hk)
  have hs : 0 < x.delta i := by
    simp only [x, fields, Shear.T_diag]
    exact Shear.factor_pos _ _
  exact ⟨hD, hd, he, hs, mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr Q.den_pos) hs) hs) he⟩

/-- View of the result independent of the integer realization. -/
structure Prepared {k : ℕ} (q : Fin k → ℚ) (dst w p : ℕ) (m : Memory) : Prop where
  pairs : ∀ i : Fin k, WordsAt m (dst+2*i.val) (qw (q i))
  peak : m 212 = (w : ℤ)
  stride : m 254 = (tapeBound w p : ℤ)
  total : m 213 = (tapeBits k w p : ℤ)
  cut : m 251 = (k : ℤ)
  ptr : m 252 = (dst : ℤ)
  prec : m 255 = (p : ℤ)
  enough : ∀ i, ratBits (q i) ≤ w
  exactMax : w = RationalReader.maximum (fun i => ratBits (q i))

theorem Output.prepared (full : LinearIndependent ℚ B.col)
    (o : Output (fields (prepare B t) M J hk Q) a H p m) :
    Prepared (levelWidthSq B M J hk Q) a.qs (RationalReader.width B hk J Q) p m := by
  have eq := prepared_q M J hk Q t full
  have mx := prepared_peak M J hk Q t full
  refine ⟨fun i => ?_, o.prog.peak.trans (congrArg Nat.cast mx), ?_, ?_,
    o.input.cut, o.input.dst, o.input.prec, RationalReader.enough B hk M J Q, ?_⟩
  · rw [← eq]
    exact o.pairs i
  · rw [o.stride, mx]
  · rw [o.total, mx]
  · rw [← mx, Data.peak_full, eq]

theorem Prepared.header {q : Fin k → ℚ} {w n : ℕ}
    (out : Prepared q b.qs w p u) (regs : Controls b n u) :
    WordsAt u 248 (ReverseRAM.header b n k w p) :=
  ReverseRAM.header_iff.mpr ⟨regs.dim, regs.rows, regs.vec, out.cut, out.ptr, regs.tape,
    out.stride, out.prec⟩

/-- No initial value is stipulated for register 254. -/
theorem reader_run (full : LinearIndependent ℚ B.col) (sep : Separate a k)
    (h : Input (fields (prepare B t) M J hk Q) a p m) :
    let H := (fields (prepare B t) M J hk Q).fieldBits
    let w := RationalReader.width B hk J Q
    Runs (window a k H p) text m (ticks k H) (writes a.qs k) (fun u =>
      Prepared (levelWidthSq B M J hk Q) a.qs w p u ∧ w ≤ rawWidth H ∧
      Input (fields (prepare B t) M J hk Q) a p u) := by
  intro H w
  apply (intrinsic_run sep h).result
  intro v _ out
  exact ⟨out.prepared full, (prepared_peak M J hk Q t full).ge.trans out.prog.small, out.input⟩

theorem header_run (full : LinearIndependent ℚ B.col) (sep : Separate a k)
    (h : Input (fields (prepare B t) M J hk Q) a p m) (eq : a.qs = b.qs)
    (controls : Controls b (15*d+r) m) :
    let H := (fields (prepare B t) M J hk Q).fieldBits
    let w := RationalReader.width B hk J Q
    Runs (window a k H p) text m (ticks k H) (writes a.qs k) (fun u =>
      Prepared (levelWidthSq B M J hk Q) b.qs w p u ∧
      WordsAt u 248 (ReverseRAM.header b (15*d+r) k w p)) := by
  intro H w
  apply (reader_run full sep h).result
  rintro v f ⟨out, _⟩
  rw [eq] at out
  exact ⟨out, out.header (controls.frame sep f)⟩

#print axioms fields_independent
#print axioms prepared_positive
#print axioms Output.prepared
#print axioms reader_run
#print axioms header_run

end CVPRelease.VarianceRAM
