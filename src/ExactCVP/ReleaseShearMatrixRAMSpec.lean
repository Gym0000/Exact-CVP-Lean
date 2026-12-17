import ExactCVP.ReleaseKeyRow
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseFront

/-! # Input tape, physical arrays and row-major address arithmetic -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

/-- The only payload in the calling convention is the tagged bit string.
The bases of the three results can be chosen independently. -/
structure Request where
  d : ℕ
  m : ℕ
  J : ℕ
  src : ℕ
  mat : ℕ
  diag : ℕ
  lift : ℕ
  tape : Front.Bits (15*d*m)

namespace Request

variable (a : Request)

abbrev rows := 15*a.d
abbrev n := a.rows+a.m
abbrev area := a.rows*a.m
abbrev cells := a.n*a.n
def M := Front.readMatrix a.rows a.m a.tape
def T := Shear.T a.M a.J
def D := fun i => a.T i i
def B : ZM a.rows a.m := fun i j => (a.M i j).val
def exponent := blocks a.J / 15
def cut := blocks a.J % 15 * a.d
def power : ℤ := ((2^a.exponent : ℕ) : ℤ)
def width := a.J+16

theorem exp_le : a.exponent ≤ a.J := by
  unfold exponent
  cases a.J <;> simp only [blocks] <;> omega

theorem cut_le : a.cut ≤ a.rows :=
  Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide : 0 < 15)).le

theorem power_bits : bits a.power ≤ a.J+1 := by
  rw [power, Setup.bits_nat, Nat.size_pow]
  exact Nat.succ_le_succ a.exp_le

def digit (i : Fin a.area) : ℤ := Pilot.B.tag (a.tape i) - 1

theorem digit_bit (i : Fin a.area) : a.digit i = 0 ∨ a.digit i = 1 := by
  unfold digit
  cases a.tape i <;> decide

theorem digit_eq (i : Fin a.rows) (j : Fin a.m) :
    a.digit (Front.position i j) = a.B i j := by
  change _ = ((Front.bit (a.tape (Front.position i j))).val : ℤ)
  unfold digit
  cases a.tape (Front.position i j) <;> rfl

/-- Conversion from the input cursor to the offset in the square.
Each preceding row and the current row contribute one extra prefix. -/
def cross (k : Fin a.area) := k.val + (k.val/a.m + 1)*a.rows

theorem cross_eq (k : Fin a.area) :
    a.cross k = k.divNat.val*a.n + (a.rows + k.modNat.val) := by
  have eq := Edge.flat_index k
  unfold cross n
  change k.val + (k.divNat.val+1)*a.rows = _
  rw [Nat.add_mul, one_mul, Nat.mul_add, ← eq]
  ring

theorem cross_lt (k : Fin a.area) : a.cross k < a.cells := by
  rw [cross_eq]
  exact Edge.flat_bound (k.divNat.castAdd a.m) (k.modNat.natAdd a.rows)

theorem cross_pos (i : Fin a.rows) (j : Fin a.m) :
    a.cross (Front.position i j) = i.val*a.n + (a.rows+j.val) := by
  rw [cross_eq]
  have e : ((Front.position i j).divNat, (Front.position i j).modNat) = (i,j) :=
    finProdFinEquiv.symm_apply_apply (i,j)
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem area_le : a.area ≤ a.cells :=
  Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)

end Request

structure Input (a : Request) (s : Memory) : Prop where
  dim : s 210 = a.d
  cols : s 211 = a.m
  level : s 212 = a.J
  src : s 213 = a.src
  mat : s 214 = a.mat
  diag : s 215 = a.diag
  lift : s 216 = a.lift
  tags : Pilot.B.Tagged s a.src (List.ofFn a.tape)

structure Output (a : Request) (s : Memory) : Prop where
  matrix : Edge.TableAt s a.mat a.T
  diagonal : Edge.RowAt s a.diag a.D
  binary : Edge.TableAt s a.lift a.B

def scratch := rg 20 20 ∪ ({256} : Finset ℕ)
def work := rg 30 10 ∪ ({256} : Finset ℕ)
def buffers (a : Request) := rg a.mat a.cells ∪ rg a.diag a.n ∪ rg a.lift a.area
def writes (a : Request) := scratch ∪ buffers a

structure Layout (a : Request) (W : Window) : Prop where
  src : 256 < a.src
  mat : 256 < a.mat
  diag : 256 < a.diag
  lift : 256 < a.lift
  srcEnd : a.src + a.area ≤ W.hi
  matEnd : a.mat + a.cells ≤ W.hi
  diagEnd : a.diag + a.n ≤ W.hi
  liftEnd : a.lift + a.area ≤ W.hi
  source : Disjoint (rg a.src a.area) (buffers a)
  md : Disjoint (rg a.mat a.cells) (rg a.diag a.n)
  mb : Disjoint (rg a.mat a.cells) (rg a.lift a.area)
  db : Disjoint (rg a.diag a.n) (rg a.lift a.area)
  width : a.width ≤ W.width

variable {a : Request} {W : Window} {s u : Memory}

theorem mem_scratch {i : ℕ} : i ∈ scratch ↔ (20 ≤ i ∧ i < 40) ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_work {i : ℕ} : i ∈ work ↔ (30 ≤ i ∧ i < 40) ∨ i = 256 := by
  simp only [work, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem work_sub : work ⊆ scratch := by
  intro i
  rw [mem_work, mem_scratch]
  omega

theorem scratch_sub : scratch ⊆ writes a := Finset.subset_union_left

theorem Layout.room (l : Layout a W) : 256 < W.hi :=
  l.mat.trans_le ((Nat.le_add_right ..).trans l.matEnd)

theorem Layout.n_le (l : Layout a W) : a.n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.diagEnd

theorem Layout.wide (l : Layout a W) : a.J+16 ≤ (W.env 0).width :=
  l.width.trans (by simp only [Window.env]; omega)

theorem Layout.high (l : Layout a W) {p : ℕ} (h : p ∈ buffers a) : 256 < p := by
  have := l.mat
  have := l.diag
  have := l.lift
  simp only [buffers, Finset.mem_union, mem_rg] at h
  omega

theorem Layout.reg (l : Layout a W) (p : ℕ) (lo : 40 ≤ p) (hi : p ≤ 255) :
    p ∉ writes a := by
  rw [writes, Finset.mem_union, mem_scratch]
  rintro (h|h)
  · omega
  · have := l.high h
    omega

theorem Input.read (h : Input a s) (k : Fin a.area) :
    s (a.src+k.val) = Pilot.B.tag (a.tape k) := by
  simpa [List.get_eq_getElem] using h.tags ⟨k.val, by simp⟩

theorem Input.frame (h : Input a s) (l : Layout a W) (f : SameOutside (writes a) s u) :
    Input a u := by
  refine ⟨(f _ (l.reg 210 (by decide) (by decide))).trans h.dim,
    (f _ (l.reg 211 (by decide) (by decide))).trans h.cols,
    (f _ (l.reg 212 (by decide) (by decide))).trans h.level,
    (f _ (l.reg 213 (by decide) (by decide))).trans h.src,
    (f _ (l.reg 214 (by decide) (by decide))).trans h.mat,
    (f _ (l.reg 215 (by decide) (by decide))).trans h.diag,
    (f _ (l.reg 216 (by decide) (by decide))).trans h.lift, fun i => (f _ ?_).trans (h.tags i)⟩
  have hi : i.val < a.area := by simpa using i.isLt
  have lo := l.src
  have hs := Finset.disjoint_left.mp l.source
    (show a.src + i.val ∈ rg a.src a.area by rw [mem_rg]; omega)
  rw [writes, Finset.mem_union, mem_scratch]
  exact fun h => h.elim (by omega) hs

end CVPRelease.ShearMatrixRAM

