import ExactCVP.ReleaseRouteKeysRAMDot

/-!
# Exact clocks for KeyRow's two digit programs

Before the cut, doubling costs a test and one addition. At or beyond
the cut the empty arm costs three instructions. The other blocks use
the same safety arguments as ReleaseKeyRowDigit.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag

namespace CVPRelease.RouteKeysRAM.Clock

open KeyRow
open Slots (Exact)
variable {a : Request} {w : Window} {s : Mem}

theorem loadX_exact (l : Layout a w) (h : Stored a s) (i : Fin a.n)
    (idx : s 31 = (i.val : ℤ)) :
    Exact w loadX s 2 {49} (fun v => v 49 = a.x i) := by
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
  apply Exact.block
  · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.src, idx, wi, wx, wp, ep, x49, h.coeff, bx]
    omega
  · simp [writesIn, Named.Op.lower, writeAddress]
  · simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.src, idx, ep, x49, h.coeff]

theorem parity_exact (l : Layout a w) (h : Stored a s) (i : Fin a.n)
    (idx : s 31 = (i.val : ℤ)) (zone : a.j = 0 ∨ a.rows ≤ i.val) :
    Exact w parityText s (2+2) work (fun v => v 49 = a.key i) := by
  have room := l.room
  have wide := l.wide
  have two : mag (2 : ℤ) ≤ (w.env 0).width := show 2 ≤ _ by omega
  have rd := (loadX_exact l h i idx).mono (F := work) (by simp [work])
    (next := fun v => v 49 = a.x i) (fun _ _ hv => hv)
  apply rd.seq Finset.Subset.rfl
  intro v _ hv
  have wx : mag (v 49) ≤ (w.env 0).width := by
    rw [hv]
    exact (a.input_bits _).trans (by omega)
  apply Exact.block
  · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, wx, two]
    omega
  · simp [writesIn, Named.Op.lower, writeAddress, work]
  · simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, hv, a.parity_eq i zone]

variable {i : Fin a.rows}

def scaleTicks (cut index : ℕ) := 3 + (if index < cut then 2 else 3)

theorem scale_exact (l : Layout a w) (sc : Scales a s) (idx : s 31 = (i.val : ℤ)) :
    Exact w scaleText s (scaleTicks a.cut i.val) scaleWrites
      (fun v => v 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i)) := by
  have room := l.room
  have top : a.rows ≤ w.hi := (Nat.le_add_right ..).trans l.n_le
  have wide := l.wide
  have wp : mag a.base ≤ (w.env 0).width := a.base_bits.trans (by omega)
  have wi := addr (i.isLt.le.trans top)
  have we := addr (a.cut_le.trans top)
  have zero : mag (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have init : Exact w
      (block [.sub r[47] r[23] r[31], .const r[48] 0, .add r[48] r[21] r[48]])
      s 3 scaleWrites (fun v => v 47 = (a.cut : ℤ) - i.val ∧ v 48 = a.base) := by
    apply Exact.block
    · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
        operands, Finsupp.update_apply, sc.edge, sc.power, idx, we, wi, wp, zero]
      omega
    · simp [writesIn, Named.Op.lower, writeAddress, scaleWrites]
    · simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, sc.edge, sc.power, idx]
  apply init.seq Finset.Subset.rfl
  rintro v _ ⟨flag, power⟩
  rw [a.modulus_eq]
  have test : mag (v 47) ≤ (w.env 0).width := by
    rw [flag]
    exact Loop.address_diff (a.cut_le.trans top) (i.isLt.le.trans top)
  by_cases before : i.val < a.cut
  · rw [ite_eq_left before, ite_eq_left before]
    apply positive (r := r[47]) (k := 1) (by change 0 < v 47; omega) room test
    apply atom
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, instruction, memoryAddresses, operands, power, wp]
      omega
    · simp [Named.Op.lower, writeAddress, scaleWrites]
    · simp [Named.Op.lower, eval, Finsupp.update_apply, power]
  · rw [ite_eq_right before, ite_eq_right before]
    apply skipBranch (r := r[47]) (by change ¬0 < v 47; omega) room test (by decide)
    simp [show ctl = 256 from rfl, power]

private theorem reduce_run (l : Layout a w) (h : Stored a s) (hj : 0 < a.j)
    (idx : s 31 = (i.val : ℤ)) (sum : s 41 = a.acc i a.m)
    (divisor : s 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i)) :
    Exact w reduceText s (2+2) work (fun v => v 49 = a.key (i.castAdd a.m)) := by
  have room := l.room
  have wide := l.wide
  unfold Request.n at wide
  have read := (loadX_exact l h (i.castAdd a.m) idx).mono (F := work) (by simp [work])
    (next := fun v => v 49 = a.x (i.castAdd a.m) ∧ v 41 = a.acc i a.m ∧
      v 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i))
    (fun _ f hx => ⟨hx, (f 41 (by decide)).trans sum, (f 48 (by decide)).trans divisor⟩)
  apply read.seq Finset.Subset.rfl
  rintro v _ ⟨hx,ha,hd⟩
  have wx : mag (v 49) ≤ a.wordBits + a.m := by
    rw [hx]
    exact (a.input_bits _).trans (Nat.le_add_right ..)
  have wa : mag (v 41) ≤ a.wordBits + a.m := by rw [ha]; exact a.acc_bits ..
  have wd : mag (v 48) ≤ (w.env 0).width := by
    rw [hd]
    apply (RouteKey.modulus_width le_rfl _).trans
    unfold RouteKey.residueBits
    omega
  have ws := (bits_sub_bound _ _ wx wa).trans (show a.wordBits+a.m+1 ≤ (w.env 0).width by omega)
  apply Exact.block
  · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, wd, ws]
    omega
  · simp [writesIn, Named.Op.lower, writeAddress, work]
  · simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ha, hx, hd, a.upper_eq hj i]

def upperTicks (m cut index : ℕ) := (6 + (m*12+3)) + (scaleTicks cut index + 4)

theorem upper_exact (l : Layout a w) (h : Stored a s) (hj : 0 < a.j)
    (sc : Scales a s) (idx : s 31 = (i.val : ℤ)) :
    Exact w upperText s (upperTicks a.m a.cut i.val) work (fun v => v 49 = a.key (i.castAdd a.m)) := by
  apply (dot_exact l h idx sc.height).seq Finset.Subset.rfl
  intro v f sum
  have hv := h.frame l (f.mono work_sub_writes)
  have vi := (f 31 (by simp [work])).trans idx
  have scale := (scale_exact l (sc.frame f) vi).mono (F := work) (by
      intro p
      simp only [work, scaleWrites, mem_rg, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      omega)
    (next := fun t => t 48 = RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i) ∧
      t 41 = a.acc i a.m)
    (fun _ g hd => ⟨hd, (g 41 (by decide)).trans sum⟩)
  apply scale.seq Finset.Subset.rfl
  rintro t g ⟨hd,ha⟩
  exact reduce_run l (hv.frame l (g.mono work_sub_writes)) hj
    ((g 31 (by simp [work])).trans vi) ha hd

end CVPRelease.RouteKeysRAM.Clock
