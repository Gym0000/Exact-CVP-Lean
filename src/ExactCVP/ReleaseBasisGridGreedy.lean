import ExactCVP.ReleaseBasisGridBounds

/-! # Connection to the completed greedy flag

The main contract is history independent. These specializations show how
to discharge it for a replay, including a replay from the actual original
column array, while retaining the accumulated change and all score inputs.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

variable {B : Basis m n} {U : Tiny.Change n} {P : Program} {x : State}

/-- All the original flag arrays, without imposing the old free pointer's
cleanliness on a machine that has just allocated a table there. -/
structure Payload (B : Basis m n) (t : Fin m → ℚ) (a : Bases) (X : Data m n)
    (U : Tiny.Change n) (s : Memory) : Prop where
  original : WordsAt s (SafeStart.a (Spec.cvpBits B t).length) (Input.fields B t)
  scores : Edge.TableAt s (SafeStart.free (Spec.cvpBits B t).length m n)
    (Twice.prepare B t t 0).matrix
  target : Edge.RowAt s (SafeStart.free (Spec.cvpBits B t).length m n + m*n) (GramScale.rhs B t)
  columns : Edge.TableAt s a.cols X
  rhs : Edge.RowAt s (a.cols+n*m) (GramScale.rhs B t)
  change : Edge.TableAt s a.change U

theorem PrefixFrame.payload (fr : PrefixFrame a m n g s u)
    (old : FlagLayout.Data c B t a X U n s) : Payload B t a X U u := by
  let l := (Spec.cvpBits B t).length
  have lo : 258 ≤ SafeStart.a l := (SafeStart.beyond l).1
  have endFields : SafeStart.a l + (Input.fields B t).length = SafeStart.free l m n :=
    SafeStart.free_eq B t l
  have scores : SafeStart.free l m n + (m*n+m) ≤ a.cols := old.layout.consumed
  have cap := ProjectRows.original_end old.layout
  have packed := fr.packed old.layout (GramRAM.packed_iff.mpr ⟨old.columns,old.rhs⟩)
  refine ⟨fr.words (by exact le_trans (by decide) lo) ?_ old.original, ?_, ?_,
    (GramRAM.packed_iff.mp packed).1, packed.target, fr.change old.layout U old.coeff⟩
  · change SafeStart.a l + _ ≤ _
    omega
  · intro i j
    have := Edge.flat_bound i j
    change u (SafeStart.free l m n + i.val*n + j.val) = _
    exact (fr.high _ (by omega) (by omega)).trans (old.scores i j)
  · intro i
    change u (SafeStart.free l m n + m*n + i.val) = _
    exact (fr.high _ (by omega) (by omega)).trans (old.target i)

/-- Arbitrary initial common denominator and arbitrary greedy answer tapes.
Only the updated columns and the unchanged target must satisfy the bit bound. -/
theorem replay_start {X₀ : Data m n} (tapes : Greedy.Tapes n)
    (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (clean : Guest.Clean a.free s)
    (rep : GramRebase.Represents X₀ y D B t) (full : LinearIndependent ℚ B.col)
    (updated : X = GramRebase.multiply X₀ (Greedy.replay B tapes n).change)
    (hn : 0 < n) (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    Start c L a X y D (Greedy.replay B tapes n).basis t w s := by
  have stage := Greedy.replay_represents B tapes full n
  exact ⟨header, lay, data, clean, by rw [updated]; exact rep.stage _ stage,
    stage.independent, hn, small, denBits⟩

/-- In the original flag layout the input product can be used throughout.
This theorem makes no assertion that it equals the product of the current
denominators. Every prefix keeps both the score input and the change matrix. -/
theorem greedy (tapes : Greedy.Tapes n)
    (data : FlagLayout.Data c B t a X (Greedy.replay B tapes n).change n x.mem)
    (full : LinearIndependent ℚ B.col)
    (updated : X = GramRebase.multiply (GramScale.columns B t) (Greedy.replay B tapes n).change)
    (hn : 0 < n) (small : GramRAM.Small w X (GramScale.rhs B t))
    (denBits : bits (Twice.inputDen B t : ℤ) ≤ w)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    let stage := Greedy.replay B tapes n
    ∃ z k, Execution P x z k c (Spec.cvpBits B t).length a X (GramScale.rhs B t)
        (Twice.inputDen B t) stage.basis t w ∧
      Payload B t a X stage.change z.mem ∧
      (∀ j ≤ k, ∀ v ∈ (run P j x).support, Payload B t a X stage.change v.mem) ∧
      readBasis z.mem m n = stage.basis ∧ readGrid z.mem = GridSolve.widths stage.basis ∧
      Guest.Clean (z.mem 239).toNat z.mem := by
  intro stage
  have start := replay_start tapes data.header data.layout
    (GramRAM.packed_iff.mpr ⟨data.columns, data.rhs⟩) data.clean (GramRebase.original B t)
    full updated hn small denBits
  obtain ⟨z, k, ex⟩ := placed start live here
  exact ⟨z, k, ex, (prefix_frame start ex.frame).payload data,
    fun _ hj _ hv => (ex.prefix_at hj hv).2.1.payload data, ex.result.readback.2⟩

#print axioms PrefixFrame.payload
#print axioms replay_start
#print axioms greedy

end CVPRelease.BasisGrid
