import ExactCVP.ReleaseAuxRowsRuns

/-! # Logarithmic address costs and the extra storage of one chart -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open ScalarBounds (size_mul size_add)

variable {n d r m c B w J F pc : ℕ}
  {C : LevelReuse.Cache (15*d+r)} {q : Request d r m c}

/-- An explicit bound on the magnitudes of the packed prefix only. -/
def Bounded {l : ℕ} (A : LevelReuse.Cache l) (hk : c ≤ l) (B : ℕ) : Prop :=
  ∀ i : Fin c, bits (A.target (i.castLE hk)) ≤ B ∧
    ∀ j, bits (A.entries (i.castLE hk) j) ≤ B

theorem bounded_iff {A : LevelReuse.Cache n} {hk : c ≤ n} :
    Bounded A hk B ↔ CacheLeaf.rowBits A hk ≤ B := by
  simp only [Bounded, CacheLeaf.rowBits, VarianceRAM.maximum_le, max_le_iff,
    ScalarBounds.bits_eq_size]
  rfl

theorem bits_le (h : Bounded C q.hk B) :
    CacheLeaf.shearBits C q ≤ B + q.J + 2 := by
  have := bounded_iff.mp h
  unfold CacheLeaf.shearBits ShearRAM.levelBits ShearRAM.shearBits
  omega

def fuel (n c J w : ℕ) :=
  22*n*n + 19*n + 5*J + 55 + c*(24*Nat.pow n 2 + 24*n*w + 63*n + 24*w + 68)

theorem ticks_eq (n c J w : ℕ) : ticks n c J w = fuel n c J w := by
  rw [ticks, ShearMatrixRAM.budget, ShearRAM.batchTicks_polynomial, fuel, show Nat.pow n 2 = n^2 from rfl]
  omega

theorem fuel_mono {v : ℕ} (h : w ≤ v) : ticks n c J w ≤ fuel n c J v := by
  rw [ticks_eq, fuel, fuel]
  have := Nat.mul_le_mul_left (24*n) h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- Data addresses fit this many bits independently of the placement. -/
def dataBits (n c fp : ℕ) := fp + 2*n + c + 5

theorem frontier_bits (n c F : ℕ) : (next n c F).size ≤ dataBits n c F.size := by
  have hn := Setup.size_self n
  have hc := Setup.size_self c
  have two : (2:ℕ).size ≤ 2 := by decide
  have square := size_mul hn hn
  have diag : (n*n+n).size ≤ n+n+1 := size_add square (hn.trans (Nat.le_add_left ..))
  have stride : (2+2*n).size ≤ 2+n+1 :=
    size_add (two.trans (Nat.le_add_right ..)) (size_mul two hn)
  have rows := size_mul hc stride
  have inc : (increment n c).size ≤ 2*n+c+4 :=
    size_add (diag.trans (by omega)) (rows.trans (by omega))
  rw [next_eq, dataBits]
  exact size_add (by omega) (inc.trans (by omega))

theorem address_le (n c F pc : ℕ) :
    addressBits (max (next n c F) (pc+221)) ≤ dataBits n c F.size + pc.size + 9 := by
  have code : (pc+221).size ≤ pc.size+9 :=
    size_add (Nat.le_add_right ..) ((by decide : (221:ℕ).size ≤ 8).trans (Nat.le_add_left ..))
  have := frontier_bits n c F
  exact ShearMatrixRAM.max_size (by omega) (by omega)

/-- Polynomial in rank, cut, level, integer word bound, and the binary
widths of the initial frontier and the program counter. -/
def polynomial (n c J B fp pp : ℕ) :=
  let w := B+J+2
  let A := dataBits n c fp + pp + 9
  (1 + 3*A + Nat.pow (J+16+(w+w+n+1)+A+3) 2) * fuel n c J w

theorem fee_eq (n c J F w pc : ℕ) :
    let A := addressBits (max (next n c F) (pc+221))
    fee n c J F w pc =
      (1 + 3*A + (J+16+(w+w+n+1)+A+3)^2) * fuel n c J w := by
  rw [fee, MatVec.price_eq, ticks_eq]
  rfl

theorem fee_le (h : w ≤ B+J+2) :
    fee n c J F w pc ≤ polynomial n c J B F.size pc.size := by
  have a := address_le n c F pc
  have b := fuel_mono (n := n) (c := c) (J := J) h
  rw [ticks_eq] at b
  rw [fee_eq]
  unfold polynomial
  exact Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) b

theorem count_le_fee (n c J F w pc : ℕ) : ticks n c J w ≤ fee n c J F w pc := by
  rw [fee, MatVec.price_eq]
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- The 64 scratch words, compiler cell, seven descriptors and two
publication words are the only possible low writes. -/
theorem writes_card (hd : d = 0) :
    (writes d r c J F).card ≤ 74 + increment (15*d+r) c := by
  have eq : writes d r c J F =
      ShearRAM.footprint 84 F (increment (15*d+r) c) ∪ (rg 210 7 ∪ publishWrites) := by
    ext i
    rw [mem_writes hd, next_eq]
    simp only [Finset.mem_union, ShearRAM.mem_footprint, mem_rg,
      publishWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [eq]
  have aux : (rg 210 7 ∪ publishWrites).card = 9 := by decide
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add
    (ShearRAM.footprint_card ..) aux.le).trans (by omega))

theorem inside (hd : d = 0) (high : 257 < F) (i : ℕ) (hi : i ∈ writes d r c J F) :
    i < next (15*d+r) c F := by
  rw [mem_writes hd] at hi
  have grow : F ≤ next (15*d+r) c F := by rw [next_eq]; exact Nat.le_add_right ..
  omega

/-- Sparse bit-space charges only possibly modified cells. The count of
cells is independent of F, and address storage uses its binary width. -/
def spaceBudget (n c J B fp : ℕ) :=
  let w := B+J+2
  let A := dataBits n c fp
  (74+increment n c) * (A + (2*(J+16+(w+w+n+1)+A+2)+1) + 1)

theorem extra_le (h : w ≤ B+J+2) :
    ShearRAM.extra (window n c J F w) (74+increment n c) ≤ spaceBudget n c J B F.size := by
  have a : addressBits (next n c F) ≤ dataBits n c F.size := frontier_bits n c F
  simp only [ShearRAM.extra, window, Window.env, ShearRAM.width, Nat.max_zero, spaceBudget]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms window
#print axioms ticks
#print axioms fee
#print axioms fuel
#print axioms polynomial
#print axioms spaceBudget
#print axioms bounded_iff
#print axioms fee_le
#print axioms writes_card
#print axioms extra_le

end CVPRelease.AuxRows
