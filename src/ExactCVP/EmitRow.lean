import ExactCVP.EmitStream
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/-- Original indices in a contiguous segment of a sorted table. -/
def Cells {u : ℕ} (m : Memory) (a : ℕ) (xs : List (Fin u)) : Prop :=
  ∀ i : Fin xs.length, m (a+i.val) = ((xs.get i).val : ℤ)

theorem cells_cons {u a : ℕ} {m : Memory} {x : Fin u} {xs : List (Fin u)}
    (h : Cells m a (x :: xs)) : m a = (x.val : ℤ) ∧ Cells m (a+1) xs := by
  refine ⟨by simpa using h 0, fun i => ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm 1] using h i.succ

theorem cells_preserved {u a : ℕ} {m z : Memory} {xs : List (Fin u)}
    (h : Cells m a xs) (eq : ∀ i, a ≤ i → i < a+xs.length → z i = m i) :
    Cells z a xs := fun i => (eq _ (by omega) (by omega)).trans (h i)

theorem cells_frame {u a r p n : ℕ} {m z : Memory} {xs : List (Fin u)}
    (h : Cells m a xs) (fr : SameOutside (area r p n) m z)
    (small : r ≤ 256) (high : 256 < a) (endAt : a+xs.length ≤ p) :
    Cells z a xs := by
  apply cells_preserved h
  intro i _ _
  exact area_read fr (by omega) (by omega) (by omega)

/- Register 20 advances through the output. Registers 21 and 22 count and
   scan the right segment, 23 holds the loaded index, and 24 is the left index. -/
def pairOps : Ops :=
  [.load r[23] r[22], .add r[22] r[22] r[33], .sub r[21] r[21] r[33],
   .store r[20] r[24], .add r[20] r[20] r[33],
   .store r[20] r[23], .add r[20] r[20] r[33]]

def rowCode : Text := .whilePos r[21] (block pairOps)

theorem pair_run {w : Window} {m : Memory} {u a p n : ℕ} {x y : Fin u}
    (high : 256 < a) (sep : a < p) (endAt : p+2 ≤ w.hi)
    (size : u ≤ w.hi) (len : n+1 ≤ w.hi)
    (dst : m 20 = (p : ℤ)) (cnt : m 21 = ((n+1 : ℕ) : ℤ)) (src : m 22 = (a : ℤ))
    (left : m 24 = (x.val : ℤ)) (one : m 33 = 1) (right : m a = (y.val : ℤ)) :
    Runs w (block pairOps) m 7 (area 24 p [(x,y)].length)
      (fun z => Written p [(x,y)] z ∧ z 21 = (n : ℤ) ∧ z 22 = ((a+1 : ℕ) : ℤ)) := by
  have word1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wordN : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word len
  have wordP : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := p+1) (by omega)
  have wordX : addressBits x.val ≤ (w.env 0).width := address_word (x.isLt.le.trans size)
  have wordY : addressBits y.val ≤ (w.env 0).width := address_word (y.isLt.le.trans size)
  have wordA : addressBits a ≤ (w.env 0).width := address_word (w := w) (i := a) (by omega)
  have wordD : addressBits p ≤ (w.env 0).width := address_word (w := w) (i := p) (by omega)
  have next : ((p : ℤ)+1).toNat = p+1 := by omega
  have ne20 : 20 ≠ p := by omega
  have ne23 : 23 ≠ p := by omega
  have ne33 : 33 ≠ p := by omega
  have ne20' : 20 ≠ p+1 := by omega
  have ne33' : 33 ≠ p+1 := by omega
  apply Runs.block
  · simp [pairOps, safeBlock, safeOp, Named.Op.lower, Op.eval, Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, dst, src, left, right, cnt, one,
      next, ne20, ne23, ne33, ne20', ne33', word1, wordN, wordP,
      wordX, wordY, wordA, wordD]; omega
  · simp [pairOps, writesIn, Named.Op.lower, Op.eval, Op.writeAddress,
      Finsupp.update_apply, dst, one, next, ne20, ne33, area_mem]
  · have onlyPair (z : Memory) : PairsAt z p [(x,y)] ↔
        z p = (x.val : ℤ) ∧ z (p+1) = (y.val : ℤ) := by
      constructor
      · intro h
        simpa using h 0
      · intro h i
        have eq : i = 0 := Fin.eq_zero i
        simpa [eq] using h
    simp [Written, onlyPair, pairOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, dst, src, cnt, left, right, one, next, ne20, ne23, ne33,
      ne20', ne33', show 21 ≠ p by omega, show 22 ≠ p by omega,
      show 21 ≠ p+1 by omega, show 22 ≠ p+1 by omega, show p ≠ 20 by omega,
      show p+1 ≠ 20 by omega]; omega

/-- One complete scan of the right segment for a fixed left index. -/
theorem row_run {w : Window} {m : Memory} {u a p : ℕ} {x : Fin u} {ys : List (Fin u)}
    (high : 256 < a) (sep : a+ys.length ≤ p) (endAt : p+2*ys.length ≤ w.hi)
    (size : u ≤ w.hi)
    (dst : m 20 = (p : ℤ)) (cnt : m 21 = (ys.length : ℤ)) (src : m 22 = (a : ℤ))
    (left : m 24 = (x.val : ℤ)) (one : m 33 = 1) (right : Cells m a ys) :
    Runs w rowCode m (10*ys.length+3) (area 24 p ys.length)
      (Written p (ys.map fun y => (x,y))) := by
  induction ys generalizing m a p with
  | nil =>
    exact stop (test := r[21]) (body := block pairOps) (by simp at sep endAt; omega)
      (by simpa using cnt) dst
  | cons y ys ih =>
    rw [List.length_cons] at sep endAt cnt ⊢
    obtain ⟨hy, tail⟩ := cells_cons right
    have pair := pair_run high (by omega) (by omega) size (by omega) dst cnt src left one hy
    let zs := ys.map fun y => (x,y)
    have len : zs.length = ys.length := List.length_map _
    have step := more (test := r[21]) (ys := zs) (j := 10*ys.length+3)
      (budget := 10*(ys.length+1)+3) (by decide) (by omega) (by omega)
      cnt (by omega) (by omega) (by omega) pair
    have loops : Runs w rowCode m (10*(ys.length+1)+3) (area 24 p ([(x,y)] ++ zs).length)
        (Written p ([(x,y)] ++ zs)) := by
      apply step
      intro z fr done regs
      rw [len]
      have hold (i : ℕ) (lo : 24 ≤ i) (hi : i < 256) :
          (z.update ctl 1) i = m i := area_read fr lo (by omega) (by omega)
      apply ih (a := a+1) (p := p+2*[(x,y)].length) (by omega)
        (by simp; omega) (by simp; omega)
      · simpa [Finsupp.update_apply, show (20 : ℕ) ≠ ctl by decide] using done.1
      · simpa [Finsupp.update_apply, show (21 : ℕ) ≠ ctl by decide] using regs.1
      · simpa [Finsupp.update_apply, show (22 : ℕ) ≠ ctl by decide] using regs.2
      · exact (hold 24 (by decide) (by decide)).trans left
      · exact (hold 33 (by decide) (by decide)).trans one
      · exact cells_frame tail fr (by decide) (by omega) (by omega)
    simpa only [List.length_append, List.length_cons, List.length_nil, len, Nat.add_comm 1,
      List.cons_append, List.nil_append, List.map_cons, zs] using loops

end Emit
end Pilot.B
