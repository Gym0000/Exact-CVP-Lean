import ExactCVP.EmitRow
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/- Registers 25 and 26 count and scan the left segment. Registers 27 and 28
   retain the length and starting address of the right segment for every row. -/
def startOps : Ops :=
  [.load r[24] r[26], .add r[26] r[26] r[33], .sub r[25] r[25] r[33],
   .add r[21] r[27] r[32], .add r[22] r[28] r[32]]

def lineCode : Text := .seq (block startOps) rowCode

def productCode : Text := .whilePos r[25] lineCode

theorem start_run {w : Window} {m : Memory} {u a b n l : ℕ} {x : Fin u}
    (high : 256 < a) (inA : a < w.hi) (size : u ≤ w.hi)
    (len : n+1 ≤ w.hi) (inB : b+l ≤ w.hi)
    (cnt : m 25 = ((n+1 : ℕ) : ℤ)) (src : m 26 = (a : ℤ))
    (num : m 27 = (l : ℤ)) (base : m 28 = (b : ℤ))
    (zero : m 32 = 0) (one : m 33 = 1) (left : m a = (x.val : ℤ)) :
    Runs w (block startOps) m 5 (Finset.Ico 21 27)
      (fun z => z 21 = (l : ℤ) ∧ z 22 = (b : ℤ) ∧ z 24 = (x.val : ℤ) ∧
        z 25 = (n : ℤ) ∧ z 26 = ((a+1 : ℕ) : ℤ)) := by
  have word1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wordN : bits ((n : ℤ)+1) ≤ (w.env 0).width := by simpa using address_word len
  have wordX : addressBits x.val ≤ (w.env 0).width := address_word (x.isLt.le.trans size)
  have wordA : addressBits a ≤ (w.env 0).width := address_word inA.le
  have wordB : addressBits b ≤ (w.env 0).width := address_word (w := w) (i := b) (by omega)
  have wordL : addressBits l ≤ (w.env 0).width := address_word (w := w) (i := l) (by omega)
  apply Runs.block
  · simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.eval, Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, src, left, cnt, num, base, zero, one,
      word1, wordN, wordX, wordA, wordB, wordL, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [startOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      src, left, cnt, num, base, zero, one]

theorem line_run {w : Window} {m : Memory} {u a b p n : ℕ} {x : Fin u} {ys : List (Fin u)}
    (high : 256 < a) (inA : a < p) (highB : 256 < b) (inB : b+ys.length ≤ p)
    (endAt : p+2*ys.length ≤ w.hi) (size : u ≤ w.hi) (len : n+1 ≤ w.hi)
    (dst : m 20 = (p : ℤ)) (cnt : m 25 = ((n+1 : ℕ) : ℤ)) (src : m 26 = (a : ℤ))
    (num : m 27 = (ys.length : ℤ)) (base : m 28 = (b : ℤ))
    (zero : m 32 = 0) (one : m 33 = 1) (left : m a = (x.val : ℤ)) (right : Cells m b ys) :
    Runs w lineCode m (10*ys.length+8) (area 27 p (ys.map fun y => (x,y)).length)
      (fun z => Written p (ys.map fun y => (x,y)) z ∧
        z 25 = (n : ℤ) ∧ z 26 = ((a+1 : ℕ) : ℤ)) := by
  have setup := start_run high (by omega) size len (by omega) cnt src num base zero one left
  rw [List.length_map]
  apply prepare (s := 24) (b := 10*ys.length+3) setup _ (by decide) (by omega)
  · rintro z fr ⟨cy, py, vx, cx, px⟩
    have ys' : Cells z b ys := by
      apply cells_preserved right
      intro i _ _
      exact fr _ (by rw [Finset.mem_Ico]; omega)
    have row := row_run highB inB endAt size ((fr 20 (by simp)).trans dst) cy py vx
      ((fr 33 (by simp)).trans one) ys'
    exact row.result fun _ kept out => ⟨out,
      (area_read kept (by decide) (by decide) (by omega)).trans cx,
      (area_read kept (by decide) (by decide) (by omega)).trans px⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [area_mem]
    omega

/-- A product streams one row per left index, with no assumption that the
right segment is nonempty. Its length alone does not pay for the left scan. -/
theorem product_run {w : Window} {m : Memory} {u a b p : ℕ} {xs ys : List (Fin u)}
    (high : 256 < a) (inA : a+xs.length ≤ p) (highB : 256 < b) (inB : b+ys.length ≤ p)
    (endAt : p+2*(xs.product ys).length ≤ w.hi) (size : u ≤ w.hi)
    (dst : m 20 = (p : ℤ)) (cnt : m 25 = (xs.length : ℤ)) (src : m 26 = (a : ℤ))
    (num : m 27 = (ys.length : ℤ)) (base : m 28 = (b : ℤ))
    (zero : m 32 = 0) (one : m 33 = 1) (left : Cells m a xs) (right : Cells m b ys) :
    Runs w productCode m (11*xs.length + 10*(xs.product ys).length + 3)
      (area 27 p (xs.product ys).length) (Written p (xs.product ys)) := by
  induction xs generalizing m a p with
  | nil =>
    exact stop (test := r[25]) (body := lineCode) (by omega) (by simpa using cnt) dst
  | cons x xs ih =>
    rw [List.length_cons] at inA cnt ⊢
    have prod : (x :: xs).product ys = (ys.map fun y => (x,y)) ++ xs.product ys := rfl
    rw [prod, List.length_append, List.length_map] at endAt
    rw [prod]
    obtain ⟨hx, tail⟩ := cells_cons left
    have line := line_run high (by omega) highB inB (by omega) size (by omega)
      dst cnt src num base zero one hx right
    apply more (test := r[25]) (j := 11*xs.length + 10*(xs.product ys).length + 3)
      (by decide) (by omega) (by omega) cnt (by omega) (by omega)
      (by rw [List.length_append, List.length_map]; omega) line
    intro z fr done regs
    have hold (i : ℕ) (lo : 27 ≤ i) (hi : i < 256) :
        (z.update ctl 1) i = m i := area_read fr lo (by omega) (by omega)
    apply ih (a := a+1) (by omega) (by omega) (by omega) (by rw [List.length_map]; omega)
    · simpa [Finsupp.update_apply, show (20 : ℕ) ≠ ctl by decide] using done.1
    · simpa [Finsupp.update_apply, show (25 : ℕ) ≠ ctl by decide] using regs.1
    · simpa [Finsupp.update_apply, show (26 : ℕ) ≠ ctl by decide] using regs.2
    · exact (hold 27 (by decide) (by decide)).trans num
    · exact (hold 28 (by decide) (by decide)).trans base
    · exact (hold 32 (by decide) (by decide)).trans zero
    · exact (hold 33 (by decide) (by decide)).trans one
    · exact cells_frame tail fr (by decide) (by omega) (by omega)
    · exact cells_frame right fr (by decide) highB inB

end Emit
end Pilot.B
