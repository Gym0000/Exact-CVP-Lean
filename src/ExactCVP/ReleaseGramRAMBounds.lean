import ExactCVP.ReleaseGramRAMCode

/-!
# Signed partial sums and the numerator of the in-place update

The bound on e also accepts the result of a diagonal dot product without
increasing the coordinate width. All sizes count magnitude bits.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

def dotWidth (w m : ℕ) := 2*w + m.size
def projectWidth (w m : ℕ) := dotWidth w m + w + 1

variable {m w : ℕ} {v x y : Column m} {W : Window} {d e l a b : ℤ}

theorem word_le_dot (w m : ℕ) : w ≤ dotWidth w m := by unfold dotWidth; omega

theorem dot_le_project (w m : ℕ) : dotWidth w m ≤ projectWidth w m := by
  unfold projectWidth
  omega

theorem dot_fits (dim : m ≤ W.hi) (width : 2*w ≤ W.width) :
    dotWidth w m ≤ (W.env 0).width := by
  have h : m.size ≤ addrBits W.hi := Nat.size_le_size dim
  simp only [dotWidth, Window.env, Nat.max_zero]
  omega

theorem project_fits (dim : m ≤ W.hi) (width : 3*w ≤ W.width) :
    projectWidth w m ≤ (W.env 0).width := by
  have h : m.size ≤ addrBits W.hi := Nat.size_le_size dim
  simp only [projectWidth, dotWidth, Window.env, Nat.max_zero]
  omega

noncomputable def tailDot (v x : Column m) (k : ℕ) : ℤ :=
  ∑ i : Fin m with k ≤ i.val, v i * x i

theorem tailDot_empty (v x : Column m) : tailDot v x m = 0 := by
  simp [tailDot, Nat.not_le_of_gt (Fin.isLt _)]

theorem tailDot_zero (v x : Column m) : tailDot v x 0 = dot v x := by
  simp [tailDot, GramCore.dot_eq]

theorem tailDot_step (v x : Column m) (i : Fin m) :
    tailDot v x i.val = v i * x i + tailDot v x (i.val+1) := by
  let s := Finset.univ.filter fun j : Fin m => i.val + 1 ≤ j.val
  have cut : (Finset.univ.filter fun j : Fin m => i.val ≤ j.val) = insert i s := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold tailDot
  rw [cut, Finset.sum_insert (show i ∉ s by simp [s])]

theorem product_bits (ha : ramBits a ≤ w) (hb : ramBits b ≤ w) : ramBits (a*b) ≤ 2*w :=
  (bits_mul_bound ..).trans (by omega)

theorem tailDot_bits (hv : Fits w v) (hx : Fits w x) (k : ℕ) :
    ramBits (tailDot v x k) ≤ dotWidth w m := by
  let s := Finset.univ.filter fun i : Fin m => k ≤ i.val
  have card : s.card ≤ m := by simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [dotWidth, pow_add]
  calc
    _ ≤ ∑ i ∈ s, (v i * x i).natAbs := Int.natAbs_sum_le s _
    _ ≤ ∑ _i ∈ s, 2^(2*w) := Finset.sum_le_sum fun i _ =>
      (Nat.size_le.mp (product_bits (hv i) (hx i))).le
    _ = 2^(2*w) * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt (Nat.lt_size_self m)) (by positivity)

theorem dot_bits (hv : Fits w v) (hx : Fits w x) : ramBits (dot v x) ≤ dotWidth w m := by
  rw [← tailDot_zero]
  exact tailDot_bits hv hx _

/-- The two products, the difference and the quotient in machine order.
The quotient estimate also holds when a negative numerator rounds down. -/
theorem blend_bits (d : ℤ) (he : ramBits e ≤ dotWidth w m) (hl : ramBits l ≤ dotWidth w m)
    (ha : ramBits a ≤ w) (hb : ramBits b ≤ w) :
    ramBits (e*a) ≤ dotWidth w m + w ∧ ramBits (l*b) ≤ dotWidth w m + w ∧
    ramBits (e*a - l*b) ≤ projectWidth w m ∧ ramBits (blend d e l a b) ≤ projectWidth w m := by
  have left := (bits_mul_bound e a).trans (Nat.add_le_add he ha)
  have right := (bits_mul_bound l b).trans (Nat.add_le_add hl hb)
  have sub := bits_sub_bound _ _ left right
  have div : ramBits ((e*a - l*b)/d) ≤ ramBits (e*a - l*b) :=
    Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
  exact ⟨left, right, sub, div.trans sub⟩

theorem project_bits (d : ℤ) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) :
    Fits (projectWidth w m) (project d e v x y) :=
  fun i => (blend_bits d he (dot_bits hv hx) (hy i) (hv i)).2.2.2

#print axioms dot_bits
#print axioms project_bits

end CVPRelease.GramRAM
