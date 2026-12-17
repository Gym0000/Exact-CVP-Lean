import ExactCVP.ReleaseLayerCacheCost

/-! # Arbitrary host placement, prefix control and actual machine charges -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- The fixed 153-instruction prefix is also a separately callable producer. -/
structure Preparation (P : Program) (s z : State) (F : ℕ)
    (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) : Prop where
  paid : PickRow.Charged (inputWindow F X y D k) P prepareText s z
    (prepareTicks m n k) (prepareTicks m n k) (preparePrice F X y D s.pc) (prepareWrites F m n k)
  ready : Ready F X y D k z.mem

structure Execution (P : Program) (s z : State) (F : ℕ)
    (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) : Prop where
  paid : PickRow.Charged (inputWindow F X y D k) P text s z
    (ticks m n k) (ticks m n k) (price F X y D s.pc) (writes F m n k)
  result : Result F X y D k z.mem

theorem prepare_placed (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (live : s.halted = false) (here : At P s.pc (prepareProgram s.pc)) :
    ∃ z, Preparation P s z F X y D k := by
  obtain ⟨_,path,res⟩ := prepare_exact l (l.room k (ScaledWeights.basisBits X y) (bits D))
    h hk (rep.independent full) (ScaledWeights.basis_small X y) le_rfl le_rfl
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path.steps path.frame path.writes
  exact ⟨z,ret.charge prepare_clean le_rfl (prepare_price_le F X y D s.pc hk) here,mem.symm ▸ res⟩

theorem Preparation.runs (x : Preparation P s z F X y D k) :
    Runs (inputWindow F X y D k) prepareText s.mem (prepareTicks m n k)
      (prepareWrites F m n k) (fun u => u = z.mem ∧ Ready F X y D k u) :=
  x.paid.toReturn.runs le_rfl ⟨rfl,x.ready⟩

theorem Preparation.during (x : Preparation P s z F X y D k) (l : Layout g F m n)
    (h : Input g F X y D k s.mem) {i : ℕ} {b : State} (hi : i ≤ prepareTicks m n k)
    (hb : b ∈ (run P i s).support) : Preserved g F (pivots F m n k) X y D k s.mem b.mem := by
  obtain ⟨a,c,d,_,_⟩ := order F m n k
  exact preserved l h (a.trans (c.trans d)) (x.paid.during hi hb)

/-- One state works for every enclosing program with the fragment at this PC. -/
theorem placed (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (live : s.halted = false) :
    ∃ z, Result F X y D k z.mem ∧ ∀ P, At P s.pc (program s.pc) → Execution P s z F X y D k := by
  obtain ⟨_,_,_,_,_,path,res⟩ := exact_run l (l.room k (ScaledWeights.basisBits X y) (bits D))
    h rep full hk (ScaledWeights.basis_small X y) le_rfl le_rfl
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path.steps path.frame path.writes
  have out : Result F X y D k z.mem := mem.symm ▸ res
  exact ⟨z,out,fun _ here => ⟨ret.charge clean le_rfl (price_le F X y D s.pc hk) here,out⟩⟩

theorem Execution.runs (x : Execution P s z F X y D k) :
    Runs (inputWindow F X y D k) text s.mem (ticks m n k) (writes F m n k)
      (fun u => u = z.mem ∧ Result F X y D k u) :=
  x.paid.toReturn.runs le_rfl ⟨rfl,x.result⟩

theorem Execution.during (x : Execution P s z F X y D k) (l : Layout g F m n)
    (h : Input g F X y D k s.mem) {i : ℕ} {b : State} (hi : i ≤ ticks m n k)
    (hb : b ∈ (run P i s).support) : b.halted = false ∧
      SameOutside (writes F m n k) s.mem b.mem ∧ Preserved g F (next F m n k) X y D k s.mem b.mem :=
  ⟨MatVec.live_prefix x.paid.returned x.paid.live hi hb, x.paid.during hi hb,
    preserved l h (by rw [affine]; omega) (x.paid.during hi hb)⟩

theorem Execution.words (x : Execution P s z F X y D k) :
    PrefixBounds P s (ticks m n k) (next F m n k + n)
      (width m n (ScaledWeights.basisBits X y) (bits D) +
        addressPoly F.size m n s.pc.size + 2) :=
  x.paid.bounds.mono le_rfl (Nat.add_le_add_right (Nat.add_le_add_left (address_le ..) _) 2)

theorem Execution.local_run (x : Execution P s z F X y D k) (hk : k ≤ n) :
    FlagImage.Local P s z (price F X y D s.pc) :=
  ⟨⟨_,fuel_le F X y D s.pc hk,x.paid.returned⟩,x.paid.cost,x.paid.live⟩

#print axioms prepare_placed
#print axioms Preparation.runs
#print axioms Preparation.during
#print axioms placed
#print axioms Execution.runs
#print axioms Execution.during
#print axioms Execution.words
#print axioms Execution.local_run

end CVPRelease.LayerCache
