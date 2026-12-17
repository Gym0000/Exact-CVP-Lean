import ExactCVP.ReleaseShiftBlockWords

/-!
# Resident inputs with no external resource hypotheses

Use the larger of the two array ends as the exclusive memory bound.
The window pointer is metadata and is never used by this fragment.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {m : Memory} {src base N w : ℕ} {A B C : HighBits.Edge N}

def window (src base w N : ℕ) : Window :=
  ⟨258, max src base + 3*(N*N), width w N, by decide⟩

theorem window_layout (hs : 256 < src) (hb : 256 < base)
    (sep : Disjoint (rg src (3*(N*N))) (rg base (3*(N*N)))) :
    Layout (window src base w N) src base N :=
  ⟨hs,hb,Nat.add_le_add_right (le_max_left ..) _,Nat.add_le_add_right (le_max_right ..) _,sep⟩

theorem window_width (src base w N : ℕ) :
    width w N ≤ ((window src base w N).env 0).width := by
  simp [Window.env, window]
  omega

/-- Complete physical normalization with raw register equalities and
no externally chosen window. The frame also protects the entire input. -/
theorem resident_run (pos : 0 < N) (hs : 256 < src) (hb : 256 < base)
    (sep : Disjoint (rg src (3*(N*N))) (rg base (3*(N*N))))
    (dim : m 210 = (N : ℤ)) (source : m 254 = (src : ℤ)) (dest : m 212 = (base : ℤ))
    (input : BlockABI.SignedAt m src A B C)
    (fa : ∀ i j, bits (A i j) ≤ w) (fb : ∀ i j, bits (B i j) ≤ w)
    (fc : ∀ i j, bits (C i j) ≤ w) :
    Runs (window src base w N) text m (ticks w N) (writes base N)
      (Result src base w A B C) :=
  shift_run pos (window_layout hs hb sep) ⟨dim,source,dest⟩ input fa fb fc (window_width ..)

/-- At arbitrary placement the end of this fragment suffices for the
code bound. The caller may have additional code on either side. -/
theorem resident_placed (P : Program) (s : State) (pos : 0 < N)
    (hs : 256 < src) (hb : 256 < base)
    (sep : Disjoint (rg src (3*(N*N))) (rg base (3*(N*N))))
    (r : Registers src base N s.mem) (input : BlockABI.SignedAt s.mem src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ k z, Placed (window src base w N) (s.pc+244) P s z k src base w A B C :=
  shift_placed P s _ pos (window_layout hs hb sep) r input fa fb fc (window_width ..)
    live code le_rfl

/-- Every operand has a bound depending only on the resident inputs.
This includes the actual transferred data of indirect loads and stores. -/
theorem resident_operand_bound {P : Program} {s z : State} {k L : ℕ}
    (cert : Placed (window src base w N) L P s z k src base w A B C) :
    AtSteps P k s fun mem i => ∀ v ∈ operands mem i,
      bits v ≤ w + 3*(N.log2+1) + 10 + addressBits (max src base + 3*(N*N)) + 2 := by
  simpa only [Reads, Window.env, window, Nat.max_zero, width, edgeWidth]
    using cert.reads

#print axioms window
#print axioms resident_run
#print axioms resident_placed
#print axioms resident_operand_bound

end CVPRelease.ShiftBlock
