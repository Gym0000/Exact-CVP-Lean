import ExactCVP.ReleaseGridFilterSwitch

/-! # Two passes with an adjacent output and a common pricing window -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

variable {e L : ℕ}

def dualWindow (a b d e : ℕ) (C : Cache n) (qs : List Width) :=
  window a (b+2*qs.length+64) (max d e) C qs

def dualWrites (b i j : ℕ) := writes b i ∪ (switchWrites ∪ writes (b+2*i) j)

def dualFee (a b d e n L H j : ℕ) :=
  ReverseRAM.charge (addresses a (b+2*j+64) (max d e) n L)
    (WindowStep.dataBudget H (ScalarBounds.bits n)) (dualTicks n j)

theorem dual_room (l : Layout a p b n qs.length) (C : Cache n) (d e : ℕ) (A : Basis m n) :
    let W := dualWindow a b d e C qs
    Room W a C p b 0 d qs ∧ Room W a C p (dest A b d qs) 0 e qs ∧ 320 ≤ W.hi := by
  intro W
  have fit := tight (l.grow (Nat.le_add_right b (2*qs.length+64))) C (max d e)
  have cap : b+2*qs.length+64+2*qs.length ≤ W.hi := fit.capacity
  have bound : 16*max d e ≤ W.hi := fit.depth
  obtain ⟨lo,hi⟩ := dest_le A b d qs
  have high := l.high
  refine ⟨⟨l, by omega, by omega, Nat.zero_le _, fit.fits⟩,
    ⟨l.grow lo, by omega, by omega, Nat.zero_le _, fit.fits⟩, ?_⟩
  omega

structure DualResult (a : ℕ) (C : Cache n) (A : Basis m n) (p b d e : ℕ)
    (qs : List Width) (u : Memory) : Prop where
  cold : Saved A b d qs u
  hot : Result a C A p (dest A b d qs) e qs u

theorem dual_exact (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (h : Input a (cache D X y) p b d qs u) (hot : u 121 = (e : ℤ)) :
    Exact (dualWindow a b d e (cache D X y) qs) dual u (dualSteps A d e qs)
      (dualWrites b (accepted A d qs).length (accepted A e qs).length)
      (DualResult a (cache D X y) A p b d e qs) := by
  obtain ⟨coldRoom, hotRoom, _⟩ := dual_room l (cache D X y) d e A
  have dep := hotRoom.depth
  apply (exact_run rep full hn coldRoom pos h).seq (j := 4 + fuel A e qs)
    Finset.subset_union_left Finset.subset_union_right
  intro v f res
  have hv := (f 121 (free_port l.high (by decide))).trans hot
  apply (switch_exact l coldRoom.capacity (show e ≤ (dualWindow a b d e (cache D X y) qs).hi by omega) res hv).seq (j := fuel A e qs)
    Finset.subset_union_left Finset.subset_union_right
  rintro w _ ⟨next, saved⟩
  obtain ⟨z, run, out, frame, pre⟩ := exact_run rep full hn hotRoom pos next
  exact ⟨z, run, ⟨saved.frame l.high frame, out⟩, frame, pre⟩

theorem dual_runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (h : Input a (cache D X y) p b d qs u) (hot : u 121 = (e : ℤ)) :
    Runs (dualWindow a b d e (cache D X y) qs) dual u (dualTicks n qs.length)
      (dualWrites b (accepted A d qs).length (accepted A e qs).length)
      (DualResult a (cache D X y) A p b d e qs) :=
  (dual_exact rep full hn l pos h hot).runs.mono (Finset.Subset.refl _) (dualSteps_le ..)
    (fun _ _ out => out)

theorem dual_cost {E : Finset ℕ} (l : Layout a p b n qs.length)
    (h : Metered (dualWindow a b d e C qs) dual E P s z (dualSteps A d e qs) L) :
    z.time ≤ s.time + dualFee a b d e n L (fields C qs) qs.length := by
  apply h.span.time.trans
  apply Nat.add_le_add_left
  change ReverseRAM.charge (addressBits (max (dualWindow a b d e C qs).hi L))
    (WindowStep.dataBudget (fields C qs) (ScalarBounds.bits n)) _ ≤ _
  have bound := address_le (l.grow (Nat.le_add_right b (2*qs.length+64))) C (max d e) L
  unfold dualFee ReverseRAM.charge
  apply Nat.mul_le_mul _ (dualSteps_le ..)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bound) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left bound _) _) 2)

#print axioms dual_exact
#print axioms dual_runs
#print axioms dual_cost

end CVPRelease.GridFilter
