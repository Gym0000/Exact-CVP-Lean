import ExactCVP.ReleaseGridFilterPlaced

/-! # Physical space and time throughout a call -/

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

open LinftySVP.Algorithm (space run_one)

def wordBits (a b d n L H : ℕ) :=
  2*(WindowStep.dataBudget H (ScalarBounds.bits n) + addresses a b d n L + 2)+1

def extraSpace (a b d n L H k : ℕ) :=
  (257+2*k)*(addresses a b d n L + wordBits a b d n L H + 1)

theorem write_count (b k : ℕ) : (writes b k).card ≤ 257+2*k := by
  have sub : writes b k ⊆ Finset.range 257 ∪ rg b (2*k) := by
    intro i hi
    rw [mem_writes] at hi
    rw [Finset.mem_union, Finset.mem_range, mem_rg]
    rcases hi with h|h|h
    · left; omega
    · have := scratch_bound h
      left; omega
    · exact Or.inr h
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by simp [rg]))

namespace Placed
variable {L : ℕ} {v : State} (h : Placed a C A p b d qs P s z L)
include h

theorem time_at (le : j ≤ fuel A d qs) (hv : v ∈ (run P j s).support) :
    v.time ≤ s.time + fee a b d n L (fields C qs) qs.length := by
  obtain ⟨y,hy⟩ := (run P (fuel A d qs-j) v).support_nonempty
  have mem : y ∈ (run P (fuel A d qs) s).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,hv,hy⟩
  rw [h.execution.span.run, PMF.mem_support_pure_iff] at mem
  subst y
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hy).trans h.time

theorem word_at (le : j ≤ fuel A d qs) (hv : v ∈ (run P j s).support) (i : ℕ) :
    v.mem i = s.mem i ∨ bits (v.mem i) ≤ wordBits a b d n L (fields C qs) := by
  apply (h.execution.words le hv i).imp_right
  intro small
  have addr : addressBits (window a b d C qs).hi ≤ addresses a b d n L :=
    (Nat.size_le_size (le_max_left ..)).trans (address_le h.layout C d L)
  apply small.trans
  simp only [Window.env, Nat.max_zero, wordBits]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_left addr _) 2)) 1

theorem space_at (le : j ≤ fuel A d qs) (hv : v ∈ (run P j s).support) :
    space v.mem ≤ space s.mem +
      extraSpace a b d n L (fields C qs) (accepted A d qs).length := by
  let W := window a b d C qs
  have l := tight h.layout C d
  have top : 256 < W.hi := l.top
  have cap : b+2*qs.length ≤ W.hi := l.capacity
  have len := length_le A d qs
  have limit (i : ℕ) (hi : i ∈ writes b (accepted A d qs).length) : i ≤ W.hi := by
    rw [mem_writes] at hi
    rcases hi with hit | hit | hit
    · omega
    · exact (scratch_bound hit).1.trans top.le
    · omega
  have addr : addressBits W.hi ≤ addresses a b d n L :=
    (Nat.size_le_size (le_max_left ..)).trans (address_le h.layout C d L)
  apply (DenomRAM.space_frame (h.preserved le hv).1 limit (h.word_at le hv)).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul (write_count ..)
    (Nat.add_le_add_right (Nat.add_le_add_right addr _) _)) _

theorem peak_at (le : j ≤ fuel A d qs) (hv : v ∈ (run P j s).support) :
    v.peak ≤ max s.peak (space s.mem +
      extraSpace a b d n L (fields C qs) (accepted A d qs).length) := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ j ih =>
    have bound := h.space_at le hv
    rw [run_add] at hv
    obtain ⟨w,hw,one⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at one
    exact (DenomRAM.step_peak one).trans
      (max_le (ih (Nat.le_of_succ_le le) hw) (bound.trans (le_max_right ..)))

end Placed

#print axioms Placed.time_at
#print axioms Placed.word_at
#print axioms Placed.space_at
#print axioms Placed.peak_at

end CVPRelease.GridFilter
