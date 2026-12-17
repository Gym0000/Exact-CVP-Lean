import ExactCVP.ReleaseShiftBlockRun

/-! # Execution in a caller at an arbitrary program counter -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {src base N w : ℕ} {A B C : HighBits.Edge N}

theorem text_size : (lowered text).size = 244 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 244 := by
  rw [program, fragment_length, text_size]

def charge (W : Window) (L w N : ℕ) : ℕ := W.unit L * ticks w N

theorem charge_eq (W : Window) (L w N : ℕ) :
    charge W L w N =
      (1 + 3*addressBits (max W.hi L) + (W.width + addressBits (max W.hi L) + 3)^2) *
        (117 * (N*N) + 33 * (w + 3*(N.log2+1) + 2) + 132) := rfl

/-- For each *actual* return count, the time, frame and memory claims
refer to the same run. No instructions in the continuation are charged. -/
structure Placed (W : Window) (L : ℕ) (P : Program) (s z : State) (k src base w : ℕ)
    (A B C : HighBits.Edge N) : Prop where
  count : k ≤ ticks w N
  next : z.pc = s.pc + 244
  live : z.halted = false
  span : Span W L P s z k
  cost : z.time ≤ s.time + charge W L w N
  result : Result src base w A B C z.mem
  reads : Reads W P s k
  targets : WritePrefix P s k (writes base N)
  frame : ∀ j ≤ k, ∀ v ∈ (run P j s).support, SameOutside (writes base N) s.mem v.mem

theorem shift_placed (P : Program) (s : State) (L : ℕ)
    (pos : 0 < N) (l : Layout W src base N) (r : Registers src base N s.mem)
    (input : BlockABI.SignedAt s.mem src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (wide : width w N ≤ (W.env 0).width) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) (limit : s.pc + 244 ≤ L) :
    ∃ k z, Placed W L P s z k src base w A B C := by
  obtain ⟨u,k,path,hk,out,_,pre,reads⟩ := shift_checked pos l r input fa fb fc wide
  obtain ⟨z,mem,pc,running,spans⟩ := path s rfl
  have span := spans P live code L (by rwa [text_size])
  have targets := pre P s rfl live code
  refine ⟨k,z,hk,pc,running live,span,?_,mem.symm ▸ out,reads P s rfl live code,targets,targets.frame⟩
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)

theorem Placed.preserves {P : Program} {s z : State} {k L : ℕ}
    (h : Placed W L P s z k src base w A B C) (l : Layout W src base N)
    (r : Registers src base N s.mem) (input : BlockABI.SignedAt s.mem src A B C)
    {j : ℕ} (hj : j ≤ k) {v : State} (hv : v ∈ (run P j s).support) :
    Registers src base N v.mem ∧ BlockABI.SignedAt v.mem src A B C := by
  have fr := h.frame j hj v hv
  exact ⟨r.keep l.baseHigh fr, l.preserve fr input⟩

#print axioms width
#print axioms clean
#print axioms shift_placed
#print axioms Placed.preserves

end CVPRelease.ShiftBlock
