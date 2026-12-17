import ExactCVP.ReleaseLabelMaterialShift

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

open scoped Matrix
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {p x y r n m w : ℕ}
  {C : Twice.Cleared m n} {v : Fin n → ℤ}

def accept : Ops := [.const ⟨216, by decide⟩ 1]

/-- Supply explicit vector and destination addresses to the unscaled
MatVec kernel. Its caller does not supply a multiplier or acceptance flag. -/
def callText (src dst : Fin 256) : Text :=
  .seq (block (locate ⟨213, by decide⟩ src ⟨233, by decide⟩ ⟨211, by decide⟩))
    (.seq (block (locate ⟨214, by decide⟩ dst ⟨233, by decide⟩ ⟨210, by decide⟩))
    (.seq (block accept) MatVec.imageText))

def callTicks (m n : ℕ) := 2+(2+(1+MatVec.ticks m n))
def descriptors : Finset ℕ := {213,214,216}
def callTemps := MatVec.scratch ∪ descriptors
def callWrites (p m : ℕ) := callTemps ∪ rg p m

theorem accept_exact (room : 256 < W.hi) :
    ∃ z, ExactRun W (block accept) s z 1 {216} ∧ z 216 = 1 := by
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W accept s := by
    simp [accept, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses, w1]
    omega
  have wr : writesIn {216} accept s := by
    simp [accept, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [accept, evalBlock, Named.Op.lower, eval]

theorem image_eq (C : Twice.Cleared m n) (v : Fin n → ℤ) :
    Matrix.of C.matrix *ᵥ v = C.image v := by
  funext i
  rw [Twice.Cleared.image_eq]
  rfl

theorem image_fits (hc : FitsTable w C.matrix) (hv : Fits w v) :
    Fits (MatVec.sumWidth w n) (C.image v) := by
  rw [← image_eq]
  exact MatVec.image_bits hc hv

theorem call_exact (src dst : Fin 256) (hs : src.val ≠ 213) (hd : dst.val ≠ 213 ∧ dst.val ≠ 214)
    (i : Fin r) (lim : r ≤ W.hi)
    (mat : Buffer W p (m*n)) (xs : Buffer W x (r*n)) (ys : Buffer W y (r*m))
    (free : Disjoint (rg p (m*n)) (rg y (r*m))) (sep : Disjoint (rg x (r*n)) (rg y (r*m)))
    (num : s 210 = (m : ℤ)) (cols : s 211 = (n : ℤ)) (base : s 212 = (p : ℤ))
    (vec : s src.val = (x : ℤ)) (out : s dst.val = (y : ℤ)) (idx : s 233 = (i.val : ℤ))
    (data : TableAt s p C.matrix) (row : RowAt s (x+i.val*n) v)
    (hc : FitsTable w C.matrix) (hv : Fits w v) (wide : 3*w ≤ W.width) :
    ∃ z, ExactRun W (callText src dst) s z (callTicks m n) (callWrites (y+i.val*m) m) ∧
      z 214 = ((y+i.val*m : ℕ) : ℤ) ∧ RowAt z (y+i.val*m) (C.image v) := by
  have wr : r.size ≤ (W.env 0).width := address_word lim
  have xm := xs.row i
  have ym := ys.row i
  have l : MatVec.Layout W p (x+i.val*n) (y+i.val*m) m n :=
    ⟨mat.high, xm.high, ym.high, mat.bound, xm.bound, ym.bound, free.mono_right (row_sub _ _ i),
      sep.mono (row_sub _ _ i) (row_sub _ _ i)⟩
  obtain ⟨a, setX, ptr⟩ := locate_exact 213 src 233 211 hs i xs xm.len wr vec idx cols
  obtain ⟨b, setY, dest⟩ := locate_exact 214 dst 233 210 hd.2 i ys ym.len wr
    ((setX.frame _ (by exact Finset.notMem_singleton.mpr hd.1)).trans out)
    ((setX.frame 233 (by decide)).trans idx) ((setX.frame 210 (by decide)).trans num)
  obtain ⟨c, flag, ok⟩ := accept_exact (s := b) mat.room
  have pre := (setX.enlarge (show _ ⊆ descriptors by decide)).seq
    ((setY.enlarge (by decide)).seq (flag.enlarge (by decide)))
  have args : MatVec.Args p (x+i.val*n) (y+i.val*m) m n (c 215) true c :=
    ⟨(pre.frame _ (by decide)).trans num, (pre.frame _ (by decide)).trans cols,
      (pre.frame _ (by decide)).trans base,
      (flag.frame _ (by decide)).trans ((setY.frame _ (by decide)).trans ptr),
      (flag.frame _ (by decide)).trans dest, rfl, ok⟩
  have away {d k : ℕ} (h : Buffer W d k) : Disjoint (rg d k) descriptors := by
    apply Finset.disjoint_left.mpr
    intro j hj e
    have := h.above hj
    simp only [descriptors, Finset.mem_insert, Finset.mem_singleton] at e
    omega
  have input : MatVec.Inputs p (x+i.val*n) w (Matrix.of C.matrix) v c :=
    ⟨keepTable data (away mat) pre.frame, keepRow row (away xm) pre.frame, hc, hv⟩
  obtain ⟨z, path, val, _⟩ := MatVec.image_exact l args input wide
  have sub : descriptors ⊆ callWrites (y+i.val*m) m :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have full := path.enlarge (show _ ⊆ callWrites (y+i.val*m) m from
    Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))
  rw [image_eq] at val
  exact ⟨z, (setX.enlarge ((show _ ⊆ descriptors by decide).trans sub)).seq
    ((setY.enlarge ((show _ ⊆ descriptors by decide).trans sub)).seq
    ((flag.enlarge ((show _ ⊆ descriptors by decide).trans sub)).seq full)),
    ((l.preserved path.frame).1 214 (by decide) (by decide)).trans args.dest, val⟩

#print axioms callText
#print axioms call_exact
#print axioms image_fits

end CVPRelease.LabelMaterial
