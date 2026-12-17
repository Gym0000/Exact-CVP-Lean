import ExactCVP.ReleaseWindowTableRuns

/-! # Instruction and price polynomials with a single linear factor -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open WeightJoin (limit)
variable {f m n k n₀ N w e Y B pc : ℕ} {W : Window}

theorem array_rate (m n k N : ℕ) :
    arrayTicks m n k N =
      CutGram.ticks m n k + 12*(m*(n-k)) + 8*m + 8*(N*(n-k)) + 30 := by
  unfold arrayTicks ColumnRAM.gatherTicks
  omega

theorem rate (m n k N B : ℕ) :
    ticks m n k N B = CutGram.ticks m n k + 12*(m*(n-k)) +
      8*m + 8*(N*(n-k)) + 7*N.size + 12*B + 66 := by
  rw [ticks, array_rate, scalarTicks]
  omega

def cutPoly (m n : ℕ) :=
  16*((n+1)*m) + n*(2*n+n+1)*(23*m+17) + 2*n*(10*m+25) + 18

theorem cut_le (m : ℕ) (hk : k ≤ n) : CutGram.ticks m n k ≤ cutPoly m n := by
  apply le_trans (show CutGram.ticks m n k ≤ 2*CutGram.ticks m n k by omega)
  rw [CutGram.rate, cutPoly]
  have sub := Nat.sub_le n k
  gcongr

def stepPoly (m n L B : ℕ) :=
  cutPoly m n + 12*(m*n) + 8*m + 7*L + 12*B + 66 + 8*n

theorem ticks_le (m N B : ℕ) (hk : k ≤ n) :
    ticks m n k N B ≤ (N+1)*stepPoly m n N.size B := by
  have sub := Nat.sub_le n k
  have mat := Nat.mul_le_mul_left m sub
  have rows := Nat.mul_le_mul_left N sub
  have gram := cut_le m hk
  rw [rate, Nat.succ_mul N, stepPoly, Nat.mul_add N _ (8*n), Nat.mul_left_comm N 8 n]
  omega

/-- This also covers the continuation through the 261 instructions of WeightJoin. -/
def addressPoly (a m n L c : ℕ) := a + m + n + L + c + 10
def unitPoly (a w : ℕ) := 1 + 3*a + (w + a + 2 + 1)^2

theorem address_le (f m n k N pc : ℕ) :
    (max (limit (next f m n k N) N + n) (pc+452)).size ≤
      addressPoly f.size m n N.size pc.size := by
  let a := f.size + m + n + N.size + pc.size
  have sm := Setup.size_self m
  have sn := Setup.size_self n
  have sh := (Setup.size_self (n-k)).trans (Nat.sub_le n k)
  have hf : f < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hm : m < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hn : n < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hN : N < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hp : pc < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hx : n*m < 2^a := Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  have hy : m*(n-k) < 2^a :=
    Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  have hz : N*(n-k) < 2^a :=
    Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  change _ ≤ a+10
  apply Nat.size_le.mpr
  rw [next, WeightJoin.limit_eq, base, pow_add, show (2 : ℕ)^10 = 1024 from rfl]
  omega

theorem unit_le {L : ℕ} (hi : W.hi ≤ limit (next f m n k N) N + n)
    (len : L ≤ pc + 452) :
    W.unit L ≤ unitPoly (addressPoly f.size m n N.size pc.size) W.width := by
  have addr := (Nat.size_le_size (max_le_max hi len)).trans (address_le ..)
  change unitPoly (max W.hi L).size W.width ≤ _
  unfold unitPoly
  gcongr

def feePoly (a m n n₀ L w e Y B c : ℕ) :=
  unitPoly (addressPoly a m n L c) (width m n n₀ L w e Y B) * stepPoly m n L B

theorem fee_le (f m n₀ N w e Y B pc : ℕ) (hk : k ≤ n) :
    (window f m n k N n₀ w e Y B).unit (pc+191) * ticks m n k N B ≤
      (N+1)*feePoly f.size m n n₀ N.size w e Y B pc.size := by
  rw [feePoly, Nat.mul_left_comm (N+1)]
  apply Nat.mul_le_mul _ (ticks_le m N B hk)
  apply unit_le (k := k) (N := N) (f := f) (pc := pc) (by
    change next f m n k N + n ≤ _
    unfold limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs
    omega) (by omega)

#print axioms array_rate
#print axioms rate
#print axioms cut_le
#print axioms ticks_le
#print axioms address_le
#print axioms unit_le
#print axioms feePoly
#print axioms fee_le

end CVPRelease.WindowTable
