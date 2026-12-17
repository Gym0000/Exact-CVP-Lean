import ExactCVP.ReleaseScheduleRAMHandoff

/-! # Uniform pricing over a moving clean frontier

The growth of the physical address is additive. Bounding its displacement
at zero avoids charging a new factor in the old address at each visit.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open FullTile (Locations)
open Split (BlockId)
open VerifyBlock (bitCount bitCount_eq)
open WalkFinish (product_size sum_size)

variable {a b c d T w p i f k B : ℕ} {l : Locations}
  {J : Split.IntInput a b c d} {g : BlockId a b c T}

theorem nextPad_eq (p T d k : ℕ) : nextPad p T d k = p + nextPad 0 T d k := by
  have base : FullTile.base p T d = p + FullTile.base 0 T d := by
    simp only [FullTile.base,FullTile.src,zero_add,Nat.add_assoc]
  rw [nextPad,base,(Dock.relocate ..).2.2]
  rfl

/-- Binary size of a single displacement, uniform over the block IDs. -/
def growthBits (T d w : ℕ) := 6*w + 12*bitCount T + 4*bitCount d + 48

theorem growthBits_eq (T d w : ℕ) :
    growthBits T d w = 6*w + 12*T.size + 4*d.size + 48 := by
  rw [growthBits,bitCount_eq,bitCount_eq]
  rfl

theorem displacement (small : k ≤ Edge.accWidth w d + 3*T.size + 1) :
    (nextPad 0 T d k).size ≤ growthBits T d w := by
  have sz : FullTile.Sizes 0 0 0 0 T d (T.size+d.size) := by
    constructor <;> simp
  have base := sz.base_size
  have kk := Setup.size_self k
  unfold Edge.accWidth at small
  rw [growthBits_eq]
  exact (Dock.bank_size _ _ _).trans (by omega)

/-- Increment allowed for a visit. This is a numerical inequality, with no
claim about any guest's success or about the former scratch being zero. -/
def Grows (p f T d w : ℕ) : Prop := p < f ∧ f ≤ p + 2 ^ growthBits T d w

theorem grows (small : k ≤ Edge.accWidth w d + 3*T.size + 1) (p : ℕ) :
    Grows p (nextPad p T d k) T d w := by
  refine ⟨pad_lt ..,?_⟩
  rw [nextPad_eq p]
  exact Nat.add_le_add_left (Nat.size_le.mp (displacement small)).le _

theorem physical_growth (bw : FullTile.Bounds w J) (g : BlockId a b c T) (p : ℕ) :
    let W := J.weights g
    Grows p (nextPad p T d (height (encode W.ab W.bc W.ca))) T d w := by
  obtain ⟨x,y,z⟩ := bw.signed g
  exact grows (TilePrice.height_encode_le x y z) p

/-- A cap after i visits. It is only used for the proof of the bit bound. -/
def reach (p i T d w : ℕ) := p + i * Nat.pow 2 (growthBits T d w)

theorem Grows.step {q : ℕ} (e : Grows q f T d w) (hq : q ≤ reach p i T d w) :
    f ≤ reach p (i+1) T d w := by
  unfold reach at *
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact e.2.trans (Nat.add_le_add_right hq _)

theorem reach_size (h : Positive a b c T) (hi : i ≤ count a b c T) (p d w : ℕ) :
    (reach p i T d w).size ≤ p.size + indexWidth a b c + growthBits T d w + 2 := by
  have ix := (Nat.size_le_size hi).trans h.count_size
  have mult := product_size i (2 ^ growthBits T d w)
  rw [Nat.size_pow] at mult
  unfold reach
  rw [Nat.pow_eq]
  exact (sum_size _ _).trans (by omega)

/-- Shared width depends only on the initial bit lengths and the coordinate
bit ceiling. The number of visits enters solely through its bit bound. -/
def uniformWidth (l : Locations) (a b c d T w : ℕ) :=
  prologueWidth l a b c d T + indexWidth a b c + bitCount l.pad + growthBits T d w + 2

theorem uniformWidth_eq (l : Locations) (a b c d T w : ℕ) :
    uniformWidth l a b c d T w =
      2*(a.size+b.size+c.size) + 5*d.size + 13*T.size + l.x.size + l.y.size + l.z.size +
        l.pad.size + 6*w + 50 := by
  rw [uniformWidth,prologueWidth_eq,indexWidth_eq,bitCount_eq,growthBits_eq]
  change _ + l.pad.size + _ + _ = _
  omega

theorem prologue_fits (l : Locations) (a b c d T w : ℕ) :
    prologueWidth l a b c d T ≤ uniformWidth l a b c d T w := by
  unfold uniformWidth
  omega

theorem header_fits (l : Locations) (a b c d T w : ℕ) :
    indexWidth a b c ≤ uniformWidth l a b c d T w := by
  unfold uniformWidth
  omega

theorem epilogue_fits (h : Positive a b c T) (hi : i ≤ count a b c T)
    (hf : f ≤ reach l.pad i T d w) :
    epilogueWidth a b c f ≤ uniformWidth l a b c d T w := by
  have fs := (Nat.size_le_size hf).trans (reach_size h hi l.pad d w)
  rw [epilogueWidth_eq,uniformWidth_eq,indexWidth_eq,growthBits_eq] at *
  omega

/-- Paid cost of the three control fragments alone, each at its own PC. -/
def totalBudget (l : Locations) (a b c d T w : ℕ) : Adaptive.Charge :=
  budget (24 + 13*count a b c T) (uniformWidth l a b c d T w)

theorem totalBudget_eq (l : Locations) (a b c d T w : ℕ) :
    let n := 24 + 13*((a ⌈/⌉ T)*(b ⌈/⌉ T)*(c ⌈/⌉ T))
    totalBudget l a b c d T w = ⟨n,(28 + (uniformWidth l a b c d T w+12)^2)*n⟩ := by
  rw [totalBudget,count_ceilings]
  rfl

#print axioms growthBits
#print axioms reach
#print axioms uniformWidth
#print axioms totalBudget
#print axioms physical_growth
#print axioms epilogue_fits
#print axioms totalBudget_eq

end CVPRelease.ScheduleRAM
