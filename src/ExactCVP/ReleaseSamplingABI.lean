import ExactCVP.ReleaseIntegerSampler
import ExactCVP.Base

/-!
# Shared register interface for the shifted sampler

The squared width and the center are in reduced rational form. A bit
block has an index word followed by a coin word. Every attempted block
reserves the full two words even when its index is invalid.
-/
namespace CVPRelease.SamplingABI
open GDD.Sampling
open LinftySVP.Algorithm (Memory)

structure Input (m : Memory) (q c : ℚ) (p : ℕ) : Prop where
  qnum : m 220 = q.num
  qden : m 221 = q.den
  cnum : m 222 = c.num
  cden : m 223 = c.den
  precision : m 224 = p

def b (q : ℚ) := ScalarBounds.width q
def T (p : ℕ) := p + 3
def h (p : ℕ) := ScalarBounds.coinBits p
def count (q c : ℚ) (p : ℕ) := Scalar.count (.shifted c) (b q) (T p)
def lo (q c : ℚ) (p : ℕ) := ScalarBounds.lower c (scalarRadius (b q) (T p))
def indexSize (q c : ℚ) (p : ℕ) := Nat.clog 2 (count q c p)
def blockSize (q c : ℚ) (p : ℕ) := indexSize q c p + h p
def tapeSize (q c : ℚ) (p : ℕ) := ScalarBounds.attempts p * blockSize q c p

structure Header (m : Memory) (q c : ℚ) (p : ℕ) : Prop extends Input m q c p where
  mode : m 230 = ScalarBounds.nearest c
  lower : m 231 = lo q c p
  cells : m 232 = count q c p
  indexBits : m 233 = indexSize q c p
  coinBits : m 234 = h p
  attempts : m 235 = ScalarBounds.attempts p
  total : m 236 = tapeSize q c p

def test (q c : ℚ) (p i u : ℕ) : Option ℤ :=
  if i < count q c p then
    let k := lo q c p + (i:ℤ)
    if u < IntegerSampler.ticket q c (h p) k then some k else none
  else none

structure Words (m : Memory) (i u : ℕ) : Prop where
  index : m 240 = i
  coin : m 241 = u

def Answer (m : Memory) (result : Option ℤ) : Prop :=
  match result with
  | none => m 242 = 0
  | some k => m 242 = 1 ∧ m 243 = k

theorem count_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    count q c p = scalarWindowCount (.shifted c) (scalarCeilWidth q) (p+3) := by
  rw [count,b,ScalarBounds.width_eq hq, Scalar.count_eq,T]

theorem lo_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    lo q c p = scalarWindowLo (.shifted c) (scalarCeilWidth q) (p+3) := by
  rw [lo,b,ScalarBounds.width_eq hq, ScalarBounds.lower_eq,T]

theorem tape_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    tapeSize q c p = Scalar.tapeBits (.shifted c) q (1/2^p) := by
  rw [tapeSize,blockSize,indexSize,count_eq hq,Scalar.tapeBits_eq,
    ScalarBounds.scalarBudgetJ_dyadic,ScalarBounds.scalarBudgetCoinBits_eq,
    ScalarBounds.scalarBudgetT_eq]
  rfl

end CVPRelease.SamplingABI
