import ExactCVP.ReleaseWindowTablePlaced

/-! # A common window and price for direct fall-through into WeightJoin -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open WeightJoin (limit quartic)

def joined : Text := .seq text WeightJoin.text
def joinedProgram (pc : ℕ) := fragment ctl (lowered joined) pc

theorem joined_size : (lowered joined).size = 452 := rfl
theorem joined_clean : coinFree (lowered joined) = true := rfl

theorem calls {P : Program} {pc : ℕ} (here : At P pc (joinedProgram pc)) :
    At P pc (program pc) ∧ At P (pc+191) (WeightJoin.program (pc+191)) := by
  change At P pc (fragment ctl (lowered (.seq text WeightJoin.text)) pc) at here
  exact ⟨here.first, here.second⟩

def joinedTicks (m n k N n₀ B : ℕ) :=
  ticks m n k N B + WeightJoin.ticks m (n-k) N (precision N n₀)

def joinedWrites (f m n k N : ℕ) :=
  writes f m n k N ∪ WeightJoin.writes (next f m n k N) N

theorem mem_joined {i f m n k N : ℕ} : i ∈ joinedWrites f m n k N ↔
    (20 ≤ i ∧ i < 240) ∨ i = 256 ∨ (f ≤ i ∧ i < limit (next f m n k N) N) := by
  rw [joinedWrites, Finset.mem_union, mem_writes, WeightJoin.mem_writes]
  unfold next limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs scoreBase
    rowBase targetBase base
  omega

def precisionPoly (L n₀ : ℕ) := L + n₀^3 + 3

theorem precision_eq (N n₀ : ℕ) : precision N n₀ = precisionPoly N.size n₀ := by
  rw [precision, ScalarBounds.bits_eq_size]
  rfl

def joinedWidth (m n n₀ L w e Y B : ℕ) :=
  let g := GramActual.field m n w
  width m n n₀ L w e Y B +
    quartic (2 * (4*(g+Y) + 2*n + m + 2 + 2*(g+e)) + B + 1 + precisionPoly L n₀)

def joinedWindow (f m n k N n₀ w e Y B : ℕ) : Window :=
  ⟨258, limit (next f m n k N) N + n, joinedWidth m n n₀ N.size w e Y B, by decide⟩

theorem join_wide (m n k N n₀ w e Y B : ℕ) :
    let g := GramActual.field m n w
    WeightJoin.width (g+Y) m (n-k) (g+e) B (precision N n₀) ≤
      joinedWidth m n n₀ N.size w e Y B := by
  intro g
  rw [WeightJoin.width_eq, precision_eq]
  have sub := (Setup.size_self (n-k)).trans (Nat.sub_le n k)
  have sm := Setup.size_self m
  have mono : Monotone quartic := by
    intro x y le
    unfold quartic
    gcongr
  exact le_trans (mono (show 2 * max (4*(g+Y)+2*(n-k).size+m.size+2) (2*(g+e)) + B + 1 +
      precisionPoly N.size n₀ ≤ 2*(4*(g+Y) + 2*n + m + 2 + 2*(g+e)) + B + 1 +
      precisionPoly N.size n₀ by omega)) (Nat.le_add_left ..)

def joinedStepPoly (m n n₀ L B : ℕ) :=
  stepPoly m n L B + (m*(10*n+17) + 201*precisionPoly L n₀ + 596)

def joinedFeePoly (a m n n₀ L w e Y B pc : ℕ) :=
  unitPoly (addressPoly a m n L pc) (joinedWidth m n n₀ L w e Y B) *
    joinedStepPoly m n n₀ L B

theorem joined_ticks_le {k n : ℕ} (m n₀ N B : ℕ) (hk : k ≤ n) :
    joinedTicks m n k N n₀ B ≤ (N+1)*joinedStepPoly m n n₀ N.size B := by
  rw [joinedTicks, joinedStepPoly, Nat.mul_add (N+1), WeightJoin.ticks_eq, precision_eq]
  apply Nat.add_le_add (ticks_le m N B hk)
  rw [Nat.succ_mul N]
  exact Nat.add_le_add (Nat.mul_le_mul_left N (by have := Nat.sub_le n k; gcongr)) (by omega)

theorem joined_fee_le {k n : ℕ} (f m n₀ N w e Y B pc : ℕ) (hk : k ≤ n) :
    (joinedWindow f m n k N n₀ w e Y B).unit (pc+452) * joinedTicks m n k N n₀ B ≤
      (N+1)*joinedFeePoly f.size m n n₀ N.size w e Y B pc.size := by
  rw [joinedFeePoly, Nat.mul_left_comm (N+1)]
  exact Nat.mul_le_mul (unit_le (f := f) (k := k) (N := N) (pc := pc) le_rfl le_rfl)
    (joined_ticks_le m n₀ N B hk)

#print axioms joined
#print axioms joinedProgram
#print axioms joined_clean
#print axioms calls
#print axioms mem_joined
#print axioms precision_eq
#print axioms join_wide
#print axioms joined_ticks_le
#print axioms joined_fee_le

end CVPRelease.WindowTable
