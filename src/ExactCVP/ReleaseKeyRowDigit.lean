import ExactCVP.ReleaseKeyRowDot

/-! # Physical selection of a modulus and computation of one digit -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

/-- The positive-level setup leaves these three words live throughout the upper scan. -/
structure Scales (a : Request) (s : Memory) : Prop where
  power : s 21 = a.base
  edge : s 23 = a.cut
  height : s 24 = a.rows

theorem Scales.frame (h : Scales a s) (f : SameOutside work s u) : Scales a u :=
  ⟨(f 21 (by simp [work])).trans h.power, (f 23 (by simp [work])).trans h.edge,
   (f 24 (by simp [work])).trans h.height⟩

def loadX : Text := block [.add r[49] r[213] r[31], .load r[49] r[49]]

def parityText : Text := .seq loadX (block [.const r[48] 2, .emod r[49] r[49] r[48]])

/-- Copy the base divisor, doubling the copy only before the cut. -/
def scaleText : Text :=
  .seq (block [.sub r[47] r[23] r[31], .const r[48] 0, .add r[48] r[21] r[48]])
    (.ifPos r[47] (.atom (.add r[48] r[48] r[48])) .skip)

def reduceText : Text :=
  .seq loadX (block [.sub r[49] r[49] r[41], .emod r[49] r[49] r[48]])

def upperText : Text := .seq dotText (.seq scaleText reduceText)

theorem loadX_run (l : Layout a w) (h : Stored a s) (i : Fin a.n)
    (idx : s 31 = (i.val : ℤ)) :
    Runs w loadX s 2 {49} (fun v => v 49 = a.x i) := by
  have room := l.room
  have top := l.srcEnd
  have hi : a.src + i.val < w.hi := by omega
  have x49 : a.src + i.val ≠ 49 := by have := l.srcLow; omega
  have wi := addr (w := w) (p := i.val) (by omega)
  have wx := addr (w := w) (p := a.src) (by omega)
  have wp := address_word hi.le
  rw [Nat.cast_add] at wp
  have ep : ((a.src : ℤ) + i.val).toNat = a.src + i.val := by omega
  have bx := (a.input_bits i).trans (show a.wordBits ≤ (w.env 0).width by have := l.wide; omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, h.src, idx, wi, wx, wp, ep, x49, h.coeff, bx]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.src, idx, ep, x49, h.coeff]

theorem parity_run (l : Layout a w) (h : Stored a s) (i : Fin a.n)
    (idx : s 31 = (i.val : ℤ)) (zone : a.j = 0 ∨ a.rows ≤ i.val) :
    Runs w parityText s (2+2) work (fun v => v 49 = a.key i) := by
  have room := l.room
  have wide := l.wide
  have two : bits (2 : ℤ) ≤ (w.env 0).width := show 2 ≤ _ by omega
  have rd := (loadX_run l h i idx).mono (F := work) (by simp [work]) le_rfl
    (next := fun v => v 49 = a.x i) (fun _ _ hv => hv)
  apply rd.seq_same
  intro v _ hv
  have wx : bits (v 49) ≤ (w.env 0).width := by
    rw [hv]
    exact (a.input_bits _).trans (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, wx, two]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, work]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hv, a.parity_eq i zone]

variable {i : Fin a.rows}

def scaleWrites : Finset ℕ := {47, 48, 256}

theorem scale_run (l : Layout a w) (sc : Scales a s) (idx : s 31 = (i.val : ℤ)) :
    Runs w scaleText s (3+(1+3)) scaleWrites
      (fun v => v 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i)) := by
  have room := l.room
  have top : a.rows ≤ w.hi := (Nat.le_add_right ..).trans l.n_le
  have wide := l.wide
  have wp : bits a.base ≤ (w.env 0).width := a.base_bits.trans (by omega)
  have wi := addr (i.isLt.le.trans top)
  have we := addr (a.cut_le.trans top)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have init : Runs w
      (block [.sub r[47] r[23] r[31], .const r[48] 0, .add r[48] r[21] r[48]])
      s 3 scaleWrites (fun v => v 47 = (a.cut : ℤ) - i.val ∧ v 48 = a.base) := by
    apply Runs.block
    · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
        operands, Finsupp.update_apply, sc.edge, sc.power, idx, we, wi, wp, zero]
      omega
    · simp [writesIn, Named.Op.lower, Op.writeAddress, scaleWrites]
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, sc.edge, sc.power, idx]
  apply init.seq_same
  rintro v _ ⟨flag, power⟩
  rw [a.modulus_eq]
  apply Loop.branch_run room (by decide)
  · change bits (v 47) ≤ _
    rw [flag]
    exact Loop.address_diff (a.cut_le.trans top) (i.isLt.le.trans top)
  · intro t ht
    simpa [Finsupp.update_apply, show ctl = 256 from rfl] using ht
  · intro pos
    change 0 < v 47 at pos
    have before : i.val < a.cut := by omega
    apply Runs.atom
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, power, wp]
      omega
    · simp [Named.Op.lower, Op.writeAddress, scaleWrites]
    · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, power, before]
  · intro neg
    change ¬0 < v 47 at neg
    have after : ¬i.val < a.cut := by omega
    exact (Runs.skip w v scaleWrites (post := fun t => t 48 = a.base) power).mono
      Finset.Subset.rfl (by decide) (fun _ _ ht => by simpa [after] using ht)

private theorem reduce_run (l : Layout a w) (h : Stored a s) (hj : 0 < a.j)
    (idx : s 31 = (i.val : ℤ)) (sum : s 41 = a.acc i a.m)
    (divisor : s 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i)) :
    Runs w reduceText s (2+2) work (fun v => v 49 = a.key (i.castAdd a.m)) := by
  have room := l.room
  have wide := l.wide
  unfold Request.n at wide
  have read := (loadX_run l h (i.castAdd a.m) idx).mono (F := work) (by simp [work])
    le_rfl (next := fun v => v 49 = a.x (i.castAdd a.m) ∧ v 41 = a.acc i a.m ∧
      v 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i))
    (fun _ f hx => ⟨hx, (f 41 (by decide)).trans sum, (f 48 (by decide)).trans divisor⟩)
  apply read.seq_same
  rintro v _ ⟨hx,ha,hd⟩
  have wx : bits (v 49) ≤ a.wordBits + a.m := by
    rw [hx]
    exact (a.input_bits _).trans (Nat.le_add_right ..)
  have wa : bits (v 41) ≤ a.wordBits + a.m := by rw [ha]; exact a.acc_bits ..
  have wd : bits (v 48) ≤ (w.env 0).width := by
    rw [hd]
    apply (RouteKey.modulus_width le_rfl _).trans
    unfold RouteKey.residueBits
    omega
  have ws := (bits_sub_bound _ _ wx wa).trans (show a.wordBits+a.m+1 ≤ (w.env 0).width by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, wd, ws]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, work]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ha, hx, hd, a.upper_eq hj i]

def upperCost (m : ℕ) := (6 + (m*12 + 3)) + (7 + 4)

/-- Produces the Euclidean residue in 49, without changing the loop index,
the base divisor, or any memory in the destination. -/
theorem upper_run (l : Layout a w) (h : Stored a s) (hj : 0 < a.j)
    (sc : Scales a s) (idx : s 31 = (i.val : ℤ)) :
    Runs w upperText s (upperCost a.m) work (fun v => v 49 = a.key (i.castAdd a.m)) := by
  apply (dot_run l h idx sc.height).seq_same
  intro v f sum
  have hv := h.frame l (f.mono work_sub_writes)
  have vi := (f 31 (by simp [work])).trans idx
  have scale := (scale_run l (sc.frame f) vi).mono (F := work) (by
      intro p
      simp only [work, scaleWrites, mem_rg, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      omega)
    le_rfl (next := fun t => t 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i) ∧
      t 41 = a.acc i a.m)
    (fun _ g hd => ⟨hd, (g 41 (by decide)).trans sum⟩)
  apply scale.seq_same
  rintro t g ⟨hd,ha⟩
  exact reduce_run l (hv.frame l (g.mono work_sub_writes)) hj
    ((g 31 (by simp [work])).trans vi) ha hd

end CVPRelease.KeyRow
