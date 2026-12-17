import ExactCVP.ReleaseLayerCacheRuns

/-! # Exact visit counts and a polynomial in original input widths -/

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


theorem prepare_rate (m n k : ℕ) :
    prepareTicks m n k = CutGram.ticks m n k + 12*(m*(n-k)) + 8*m + 49 := by
  unfold prepareTicks projectTicks ColumnRAM.gatherTicks
  omega

theorem rate (m n k : ℕ) :
    ticks m n k = CutGram.ticks m n k + 12*(m*(n-k)) + 8*m + 49 +
      CacheRAM.fullTicks m (n-k) := by rw [ticks, prepare_rate]

def preparePoly (m n : ℕ) := WindowTable.cutPoly m n + 12*(m*n) + 8*m + 49

def cachePoly (m n : ℕ) :=
  16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) +
  2*(n*n*(10*m+13) + n*(10*m+25)) + 66

def stepPoly (m n : ℕ) := preparePoly m n + cachePoly m n

theorem prepare_le (m : ℕ) (hk : k ≤ n) : prepareTicks m n k ≤ preparePoly m n := by
  rw [prepare_rate,preparePoly]
  have h := WindowTable.cut_le m hk
  have hh := Nat.sub_le n k
  gcongr

theorem ticks_le (m : ℕ) (hk : k ≤ n) : ticks m n k ≤ stepPoly m n := by
  refine Nat.add_le_add (prepare_le m hk) ?_
  apply le_trans (show CacheRAM.fullTicks m (n-k) ≤ 2*CacheRAM.fullTicks m (n-k) by omega)
  rw [CacheRAM.full_rate, cachePoly]
  have h := Nat.sub_le n k
  gcongr

def addressPoly (a m n c : ℕ) := a + m + 2*n + c + 10

theorem address_le (F m n k pc : ℕ) :
    (max (next F m n k + n) (pc+316)).size ≤ addressPoly F.size m n pc.size := by
  let a := F.size + m + 2*n + pc.size
  have sm := Setup.size_self m
  have sn := Setup.size_self n
  have sh := (Setup.size_self (n-k)).trans (Nat.sub_le n k)
  have hf : F < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hm : m < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hn : n < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hp : pc < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hx : n*m < 2^a := Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  have hy : (n-k)*m < 2^a :=
    Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  have hz : (n-k)*(n-k) < 2^a :=
    Nat.size_le.mp ((WeightJoin.product_size ..).trans (by unfold a; omega))
  change _ ≤ a+10
  apply Nat.size_le.mpr
  rw [affine, increment, CacheRAM.cells, Nat.succ_mul n, Nat.succ_mul (n-k), pow_add,
    show (2 : ℕ)^10 = 1024 from rfl]
  omega

def unitPoly (a m n w e c : ℕ) :=
  WindowTable.unitPoly (addressPoly a m n c) (width m n w e)

def pricePoly (a m n w e c : ℕ) := unitPoly a m n w e c * stepPoly m n

def price (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (pc : ℕ) :=
  pricePoly F.size m n (ScaledWeights.basisBits X y) (bits D) pc.size

def preparePrice (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (pc : ℕ) :=
  unitPoly F.size m n (ScaledWeights.basisBits X y) (bits D) pc.size * preparePoly m n

theorem unit_le {L pc : ℕ} (h : L ≤ pc+316) :
    (window F m n k w e).unit L ≤ unitPoly F.size m n w e pc.size := by
  have addr := (Nat.size_le_size (max_le_max (le_refl (next F m n k + n)) h)).trans
    (address_le F m n k pc)
  change WindowTable.unitPoly (max (next F m n k + n) L).size (width m n w e) ≤ _
  unfold unitPoly WindowTable.unitPoly
  gcongr

theorem price_le (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (pc : ℕ) (hk : k ≤ n) :
    (inputWindow F X y D k).unit (pc+316) * ticks m n k ≤ price F X y D pc :=
  Nat.mul_le_mul (unit_le le_rfl) (ticks_le m hk)

theorem prepare_price_le (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (pc : ℕ) (hk : k ≤ n) :
    (inputWindow F X y D k).unit (pc+153) * prepareTicks m n k ≤ preparePrice F X y D pc :=
  Nat.mul_le_mul (unit_le (pc := pc) (by omega)) (prepare_le m hk)

theorem fuel_le (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (pc : ℕ) (hk : k ≤ n) :
    ticks m n k ≤ price F X y D pc := by
  refine (ticks_le m hk).trans (Nat.le_mul_of_pos_left _ ?_)
  unfold unitPoly WindowTable.unitPoly
  omega

#print axioms rate
#print axioms address_le
#print axioms ticks_le
#print axioms pricePoly
#print axioms price_le
#print axioms prepare_price_le
#print axioms fuel_le

end CVPRelease.LayerCache
