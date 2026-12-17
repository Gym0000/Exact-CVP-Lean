import ExactCVP.ReleaseQueryRAMWire

/-! # Using DenomRAM's resident denominator without disturbing its register -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y v : State} {E : Finset ℕ} {t : Text} {j b : ℕ}

variable {d : ℕ} {z : Fin m → ℚ}

/-- The adapter reads 220 and overwrites 235. All of 220 through 229
are still preserved, including through placement of the wire version. -/
def inheritOps : Ops :=
  [.const ⟨235, by decide⟩ 1, .mul ⟨235, by decide⟩ ⟨220, by decide⟩ ⟨235, by decide⟩]

def preparedText : Text := .seq (block inheritOps) queryText
def preparedWire : Text := .seq (block inheritOps) wireText

def preparedWidth (A : Basis m n) (z : Fin m → ℚ) (w : ℕ) :=
  max (Spec.cvpBits A z).length w

theorem prepared_bounds (h : DenomRAM.Prepared A z p s) (hd : FitsTable w D) :
    Bounds (preparedWidth A z w) (Twice.inputDen A z) (cleared A z) D := by
  have h0 := h.positive
  have he := h.width.1
  rw [h.common] at h0 he
  refine ⟨h0, he.trans (le_max_left ..), ?_, fun i j => (hd i j).trans (le_max_right ..)⟩
  intro i j
  have hentry : s (p+i.val*n+j.val) = cleared A z i j := h.matrix z 0 i j
  rw [Nat.add_assoc] at hentry
  rw [← hentry]
  have lt := Edge.flat_bound i j
  exact (h.width.2 ⟨i.val*n+j.val,by omega⟩).trans (le_max_left ..)

theorem inherit_run (lay : Layout W p q r m n) (args : Args p q r m n (s 235) s)
    (h : DenomRAM.Prepared A z p s) (right : TableAt s q D)
    (hw : (Spec.cvpBits A z).length ≤ W.width) :
    Runs W (block inheritOps) s 2 {235}
      (Input p q r (Twice.inputDen A z) (cleared A z) D) := by
  have room := lay.room
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have den : bits (s 220) ≤ (W.env 0).width := h.width.1.trans (hw.trans (by
    simp only [Window.env]
    omega))
  have safe : safeBlock W inheritOps s := by
    simp [inheritOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, den]
    omega
  have wr : writesIn {235} inheritOps s := by
    simp [inheritOps, writesIn, lower, writeAddress]
  have path := ExactRun.ofBlock inheritOps safe wr
  have fr := path.frame
  have lp := lay.leftHigh
  have lq := lay.rightHigh
  refine path.runs ⟨⟨(fr 230 (by decide)).trans args.rows, (fr 231 (by decide)).trans args.cols,
    (fr 232 (by decide)).trans args.left, (fr 233 (by decide)).trans args.right,
    (fr 234 (by decide)).trans args.dest, ?_⟩, ?_, ?_⟩
  · simp [inheritOps, evalBlock, lower, eval, Finsupp.update_apply, h.common]
  · exact fun i j => (fr _ (by simp; omega)).trans (h.matrix z 0 i j)
  · exact fun i j => (fr _ (by simp; omega)).trans (right i j)

theorem prepared_run (lay : Layout W p q r m n) (args : Args p q r m n (s 235) s)
    (h : DenomRAM.Prepared A z p s) (right : TableAt s q D) (hd : FitsTable w D)
    (hw : width m n (preparedWidth A z w) ≤ W.width) :
    let b := preparedWidth A z w
    Runs W preparedText s (2+ticks m n b) ({235} ∪ writes r m n)
      (fun u => Output r b (Rect.computeQuery A D) u ∧
        Input p q r (Twice.inputDen A z) (cleared A z) D u) := by
  have le : (Spec.cvpBits A z).length ≤ W.width := by unfold width preparedWidth at hw; omega
  apply (inherit_run lay args h right le).seq
  exact fun _ _ inp => query_run lay inp (twice_rep A z) (prepared_bounds h hd) hw

theorem prepared_wire_run (lay : Layout W p q r m n) (args : Args p q r m n (s 235) s)
    (h : DenomRAM.Prepared A z p s) (right : TableAt s q D) (hd : FitsTable w D)
    (hw : width m n (preparedWidth A z w) ≤ W.width)
    (dest : s 204 = (d : ℤ))
    (enc : OutStream.Layout W false r d (count m n) (width m n (preparedWidth A z w))) :
    let b := preparedWidth A z w
    Runs W preparedWire s (2+wireTicks m n b)
      ({235} ∪ wireWrites r d m n (Spec.svpBits (Rect.computeQuery A D)).length)
      (Encoded r d b (Rect.computeQuery A D)) := by
  have le : (Spec.cvpBits A z).length ≤ W.width := by unfold width preparedWidth at hw; omega
  apply (inherit_run lay args h right le).seq
  exact fun _ fr inp => wire_run lay inp (twice_rep A z) (prepared_bounds h hd) hw
    ((fr 204 (by decide)).trans dest) enc

#print axioms preparedText
#print axioms preparedWire
#print axioms prepared_run
#print axioms prepared_wire_run

end CVPRelease.QueryRAM
