import ExactCVP.ReleaseEndLeafLayout
import ExactCVP.ReleaseLevelBits

/-! # Polynomial per-leaf meters

The variables n, s, L, H, Y, S are the dimension, precision, child length
in bits, chart width, child field width and shear width. A counts the
bits of the bases and entry PC. Only the window endpoints depend on the
physical lengths of the arrays.
-/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {d r D k : ℕ}

/-- A single bound for both inputs to the signed matrix product. -/
def productWidth (n s H Y S : ℕ) := Y + CenterBits.outputGrowth n H s + S

def dataWidth (n s L H Y S : ℕ) :=
  (Y + 2*L + s + 4) + ReverseRAM.width n H Y s + 3 * productWidth n s H Y S

def steps (n s L H Y : ℕ) := PickRow.joinedSteps n s L H Y + (7 + MatVec.ticks n n)

def addressWidth (A n s L H : ℕ) := A + 3*n + 2*L + 6*s + H + 83

def baseBits (a : Bases) (p dst pc : ℕ) :=
  PickRow.baseBits a pc + ScalarBounds.bits p + ScalarBounds.bits dst

def timeBudget (A n s L H Y S : ℕ) :=
  ReverseRAM.charge (addressWidth A n s L H) (dataWidth n s L H Y S) (steps n s L H Y)

/-- The local certificate can use one window for the reader, register
moves and signed multiplication. The caller's unused text is uncharged. -/
def window (c : Prepared d r D k) (a : Bases) (p dst H Y : ℕ) : Window :=
  let n := 15*d+r
  let x := c.leaf
  ⟨258, max (x.joinedWindow a H Y).hi (max (p+n*n) (dst+n)),
    dataWidth n x.p (ScalarBounds.bits c.xs.length) H Y (ShearRAM.shearBits c.J), Nat.le_refl _⟩

def cap (c : Prepared d r D k) (a : Bases) (p dst pc H Y : ℕ) : Adaptive.Charge :=
  let n := 15*d+r
  let L := ScalarBounds.bits c.xs.length
  ⟨steps n c.leaf.p L H Y, timeBudget (baseBits a p dst pc) n c.leaf.p L H Y
    (ShearRAM.shearBits c.J)⟩

variable {H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}

theorem reader_window (c : Prepared d r D k) (a : Bases) (p dst H Y : ℕ) :
    (c.leaf.joinedWindow a H Y).hi ≤ (window c a p dst H Y).hi ∧
    (c.leaf.joinedWindow a H Y).width ≤ (window c a p dst H Y).width := by
  refine ⟨le_max_left .., ?_⟩
  change max (Y + 2*ScalarBounds.bits c.xs.length + c.leaf.p + 4)
    (ReverseRAM.width (15*d+r) H Y c.leaf.p) ≤ dataWidth _ _ _ _ _ _
  unfold dataWidth
  omega

theorem image_width (c : Prepared d r D k) (a : Bases) (p dst H Y : ℕ) :
    3 * productWidth (15*d+r) c.leaf.p H Y (ShearRAM.shearBits c.J) ≤
      (window c a p dst H Y).width := Nat.le_add_left ..

theorem Layout.image (b : Layout c a p dst) (H Y : ℕ) :
    MatVec.Layout (window c a p dst H Y) p a.vec dst (15*d+r) (15*d+r) := by
  refine ⟨b.matrixHigh, b.reader.vecHigh, b.output.vecHigh, le_max_of_le_right (le_max_left ..),
    ?_, le_max_of_le_right (le_max_right ..), b.matrixOut.symm, b.tmpOut⟩
  exact (PickRow.reverse_layout (H := H) (Y := Y) b.reader
    (le_max_right (PickRow.prefixWidth c.xs.length c.leaf.p Y) _)).vecEnd.trans (le_max_left ..)

theorem reservation (fields : PickRow.Chart c.leaf H) : c.leaf.w ≤ H := by
  rw [PickRow.Leaf.w, LevelBits.width_eq _ c.leaf.M]
  exact CenterBits.widthBits_le fields.width

/-- Even the exclusive end of the child array is charged only through its
binary size. This includes relocated jumps of the longer dispatch program. -/
theorem address_le (hq : 0 < c.Q) (fields : PickRow.Chart c.leaf H) (a : Bases)
    (p dst pc Y : ℕ) {len : ℕ} (code : len ≤ 565) :
    addressBits (max (window c a p dst H Y).hi (pc+len)) ≤
      addressWidth (baseBits a p dst pc) (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length) H := by
  let n := 15*d+r
  let A := baseBits a p dst pc + 3*n + 2*c.xs.length.size + 6*c.leaf.p + H + 82
  rw [ScalarBounds.bits_eq_size]
  have hw := reservation fields
  have back := PickRow.address_le (c.variance_pos hq) a pc
    (PickRow.joinedWidth n c.xs.length c.leaf.p H Y) (size := 0) (by decide)
  have old : (c.leaf.joinedWindow a H Y).hi.size ≤ A := by
    apply (Nat.size_le_size (le_max_left _ _)).trans (back.trans ?_)
    change PickRow.addressBudget (PickRow.baseBits a pc) n c.leaf.p c.leaf.w c.xs.length.size ≤ A
    unfold PickRow.addressBudget A baseBits
    omega
  have ptr : p.size ≤ A ∧ dst.size ≤ A ∧ pc.size ≤ A := by
    simp only [A, baseBits, PickRow.baseBits, ScalarBounds.bits_eq_size]
    omega
  have dim : n.size ≤ A := (Setup.size_self _).trans (by unfold A; omega)
  have sq : (n*n).size ≤ A :=
    (ScalarBounds.size_mul (Setup.size_self n) (Setup.size_self n)).trans (by unfold A; omega)
  have ins : len.size ≤ A := (Nat.size_le_size code).trans
    ((show Nat.size 565 ≤ 10 by decide).trans (by unfold A; omega))
  change (max (max _ (max (p+n*n) (dst+n))) (pc+len)).size ≤ A+1
  exact PickRow.size_max (PickRow.size_max (old.trans (Nat.le_succ _))
    (PickRow.size_max (ScalarBounds.size_add ptr.1 sq) (ScalarBounds.size_add ptr.2.1 dim)))
    (ScalarBounds.size_add ptr.2.2 ins)

theorem price_le (hq : 0 < c.Q) (fields : PickRow.Chart c.leaf H)
    (a : Bases) (p dst pc Y : ℕ) :
    (window c a p dst H Y).unit (pc+(lowered text).size) * (cap c a p dst pc H Y).ticks ≤
      (cap c a p dst pc H Y).time := by
  rw [← ReverseRAM.charge_unit]
  exact ReverseRAM.charge_mono (address_le hq fields a p dst pc Y (len := (lowered text).size)
    (by rw [text_size]; decide)) le_rfl

/-- Explicit polynomial including ticket attempts, logarithmic search,
the entire reverse call, seven adapter operations and all n dot products. -/
theorem steps_eq (n s L H Y : ℕ) :
    let t := 2*L+s+3
    let B := Y + (n^2 + 2*n*H + n*s + 5*n + 2*H + 2)
    steps n s L H Y =
      (57 + 14*t + (s+2)*(9*t+16) + 13*L + 8*n +
        (9 + n * (25*n + 12*B + 73 +
          (20*B + 21*s + 325 + 774840978 * (s+3)^2 * (9*B + 639*s + 8392))))) +
        (7 + (8 + n*(10*n+15))) := by
  intro t B
  rw [steps, PickRow.joinedSteps, ReverseRAM.ticks_polynomial, (MatVec.rate n n).1]
  rfl

theorem data_eq (n s L H Y S : ℕ) :
    let t := Y + (n^2 + 2*n*H + n*s + 5*n + 2*H + 2) + s
    dataWidth n s L H Y S =
      (Y + 2*L + s + 4) +
        (4096 * (10*t+94)^2 + 10*(5*t+44) +
          (4096 * (10*t+94)^2 + 20*(5*t+44) + 2)^2 + 1) +
        3 * (Y + (n * (n + H + s + 4) + 1) + S) := by
  intro t
  rw [dataWidth, ReverseRAM.width_eq]
  rfl

theorem time_eq (A n s L H Y S : ℕ) :
    let B := A + 3*n + 2*L + 6*s + H + 83
    timeBudget A n s L H Y S =
      (1 + 3*B + (dataWidth n s L H Y S + B + 3)^2) * steps n s L H Y := rfl

#print axioms window
#print axioms cap
#print axioms dataWidth
#print axioms steps
#print axioms timeBudget
#print axioms reservation
#print axioms address_le
#print axioms price_le
#print axioms steps_eq
#print axioms data_eq
#print axioms time_eq

end CVPRelease.EndLeaf
