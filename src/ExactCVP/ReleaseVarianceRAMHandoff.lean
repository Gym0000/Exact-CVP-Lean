import ExactCVP.ReleaseVarianceRAMReader

/-! # Filling the missing part of ReverseRAM.Input -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open IntegerReverse (tapeBits)
open CVP.BinaryFiber RationalChart LevelReuse

variable {d r D k p w J H : ℕ} {m u : Memory} {a : Bases} {b : ReverseRAM.Bases}
  {x : ReverseRAM.Problem d r D k w p}

/-- Only data already required by the reverse reader, omitting the empty
slots for the variances and stride. Rows are in descending cache order. -/
structure Waiting (x : ReverseRAM.Problem d r D k w p) (b : ReverseRAM.Bases) (m : Memory) :
    Prop where
  controls : Controls b (15*d+r) m
  rows : WordsAt m b.rows (LevelReuse.rows (prepare x.A x.t) x.M x.J x.hk)
  suffix : WordsAt m (b.vec+k) (vw x.y)
  tags : Pilot.B.Tagged m b.src (List.ofFn x.tape)

/-- Separation of the output pair buffer from the other live reverse inputs. -/
structure Protected (b : ReverseRAM.Bases) (n k w p : ℕ) : Prop
    extends ReverseRAM.Separate b n k w p where
  rowsSafe : Disjoint (rg b.qs (2*k)) (rg b.rows (k*(2+2*n)))
  suffixSafe : Disjoint (rg b.qs (2*k)) (rg (b.vec+k) (n-k))
  tagsSafe : Disjoint (rg b.qs (2*k)) (rg b.src (tapeBits k w p))

theorem Waiting.rows_eq (x : ReverseRAM.Problem d r D k w p)
    (full : LinearIndependent ℚ x.A.col) :
    LevelReuse.rows (prepare x.A x.t) x.M x.J x.hk = x.rows := by
  unfold LevelReuse.rows ReverseRAM.Problem.rows
  have e (i : Fin k) :
      words (prepare x.A x.t) x.M x.J (i.rev.castLE x.hk) = x.rowWords i.rev := by
    rw [x.row_eq, words_eq x.M x.J x.t full]
    rfl
  simp only [e]

theorem Waiting.input (wait : Waiting x b m) (full : LinearIndependent ℚ x.A.col)
    (safe : Protected b (15*d+r) k w p)
    (out : Prepared x.q b.qs w p u) (fr : SameOutside (writes b.qs k) m u) :
    ReverseRAM.Input x b u := by
  have reg := wait.controls
  have controls : Controls b (15*d+r) u := by
    have high := safe.qsHigh
    exact ⟨(fr 248 (by rw [mem_writes]; omega)).trans reg.dim,
      (fr 249 (by rw [mem_writes]; omega)).trans reg.rows,
      (fr 250 (by rw [mem_writes]; omega)).trans reg.vec,
      (fr 253 (by rw [mem_writes]; omega)).trans reg.tape⟩
  apply ReverseRAM.input_iff.mpr
  refine ⟨out.header controls, ?_, ReverseRAM.widths_iff.mpr out.pairs, ?_, ?_⟩
  · rw [← Waiting.rows_eq x full]
    intro i
    have := safe.rowsHigh
    have len := i.isLt.trans_eq (rows_length (prepare x.A x.t) x.M x.J x.hk)
    refine (keep_high fr (by omega) ?_).trans (wait.rows i)
    exact fun hit => Finset.disjoint_left.mp safe.rowsSafe hit (mem_rg.mpr ⟨by omega, by omega⟩)
  · intro i
    have := safe.vecHigh
    have len : i.val < 15*d+r-k := i.isLt.trans_eq List.length_ofFn
    refine (keep_high fr (by omega) ?_).trans (wait.suffix i)
    exact fun hit => Finset.disjoint_left.mp safe.suffixSafe hit (mem_rg.mpr ⟨by omega, by omega⟩)
  · intro i
    have := safe.srcHigh
    have len : i.val < tapeBits k w p := i.isLt.trans_eq List.length_ofFn
    refine (keep_high fr (by omega) ?_).trans (wait.tags i)
    exact fun hit => Finset.disjoint_left.mp safe.tagsSafe hit (mem_rg.mpr ⟨by omega, by omega⟩)

/-- The tape index is fixed by the original chart. No maximum is supplied to RAM. -/
def request (B : Spec.Basis D (15*d+r)) (M : Maps (15*d) r) (J : ℕ) (hk : k ≤ 15*d+r)
    (t : Fin D → ℚ) (Q : ℚ) (y : Fin (15*d+r-k) → ℤ) (p : ℕ)
    (tape : Scalar.Tape (tapeBits k (RationalReader.width B hk J Q) p)) :
    ReverseRAM.Problem d r D k (RationalReader.width B hk J Q) p :=
  ⟨B, M, J, hk, t, Q, y, tape⟩

variable {B : Spec.Basis D (15*d+r)} {M : Maps (15*d) r} {hk : k ≤ 15*d+r}
  {t : Fin D → ℚ} {Q : ℚ} {y : Fin (15*d+r-k) → ℤ}
  {tape : Scalar.Tape (tapeBits k (RationalReader.width B hk J Q) p)} {W : Window}

theorem handoff (full : LinearIndependent ℚ B.col) (l : Layout W a k H p)
    (h : Input (fields (prepare B t) M J hk Q) a p m)
    (fit : (fields (prepare B t) M J hk Q).fieldBits ≤ H) (eq : a.qs = b.qs)
    (safe : Protected b (15*d+r) k (RationalReader.width B hk J Q) p)
    (wait : Waiting (request B M J hk t Q y p tape) b m) :
    let R := request B M J hk t Q y p tape
    Runs W text m (ticks k H) (writes a.qs k) (fun u =>
      ReverseRAM.Input R b u ∧ WordsAt u b.qs R.widths ∧
      Prepared R.q b.qs (RationalReader.width B hk J Q) p u ∧
      RationalReader.width B hk J Q ≤ rawWidth H) := by
  intro R
  apply (runs l h fit).result
  intro v fr result
  have out := result.prepared full
  rw [eq] at fr out
  exact ⟨wait.input full safe out fr, ReverseRAM.widths_iff.mpr out.pairs, out,
    (prepared_peak M J hk Q t full).ge.trans result.prog.small⟩

#print axioms request
#print axioms Waiting.rows_eq
#print axioms Waiting.input
#print axioms handoff

end CVPRelease.VarianceRAM
