import ExactCVP.ReleasePackRowsSetup

/-!
# A forward pass over one signed row

The inner counter is the number of unread words. At counter j the machine
points to offset d-j and its accumulator encodes exactly that prefix.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {W : Window} {m v : Memory} {p d w j q a : ℕ} {x : Fin d → ℤ}

/-- The three registers updated from one coordinate to the next. -/
structure Cursor (m : Memory) (j q a : ℕ) : Prop where
  count : m 23 = (j : ℤ)
  ptr : m 24 = (q : ℤ)
  acc : m 25 = (a : ℤ)

structure Constants (m : Memory) (w : ℕ) : Prop where
  bias : m 21 = (scale w : ℤ)
  base : m 22 = (radix w : ℤ)
  one : m 203 = 1

/-- The digit, its product and the previous prefix all fit before the
final add. No bound is imposed on the word overwritten in 26. -/
theorem horner_exact {z : ℤ} (lo : 256 < q) (hi : q < W.hi) (count : j < W.hi)
    (c : Constants m w) (cur : Cursor m (j+1) q a) (value : m q = z)
    (hz : bits z ≤ w) (wide : w+2 ≤ (W.env 0).width)
    (wa : a.size ≤ (W.env 0).width) (prod : (a * radix w).size ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block hornerOps) m v 6 innerWrites ∧
      Cursor v j (q+1) (a * radix w + digit w z) := by
  obtain ⟨dz, bound⟩ := digit_spec hz
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word hi.le
  have wj : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word count
  have wb : addressBits (scale w) = w+1 := scale_width w
  have wr : addressBits (radix w) = w+2 := radix_width w
  have wax : addressBits a ≤ (W.env 0).width := wa
  have wp : bits ((a : ℤ) * radix w) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact prod
  have wd : bits (z + scale w) ≤ (W.env 0).width := by
    rw [← dz, Setup.bits_nat]
    rw [radix_eq] at bound
    exact (Nat.size_le.mpr bound).trans (by omega)
  have safe : safeBlock W hornerOps m := by
    simp [hornerOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, cur.ptr, cur.acc, cur.count,
      c.bias, c.base, c.one, value, wb, wr, wax, wp, wd, one, wq, wj]
    omega
  have writes : writesIn innerWrites hornerOps m := by
    simp [hornerOps, writesIn, Named.Op.lower, Op.writeAddress, mem_inner]
  refine ⟨_, ExactRun.ofBlock hornerOps safe writes, ?_⟩
  constructor <;> simp [hornerOps, evalBlock, Named.Op.lower, Op.eval,
    Finsupp.update_apply, cur.ptr, cur.acc, cur.count, c.bias, c.base, c.one, value, dz]

structure Scanning (p w : ℕ) (x : Fin d → ℤ) (j : ℕ) (m : Memory) : Prop where
  consts : Constants m w
  row : Edge.RowAt m p x
  live : Cursor m j (p + (d-j)) (accum w x (d-j))

theorem Scanning.next {k : ℕ} (s : Scanning p w x j m) (high : 256 < p)
    (fr : SameOutside innerWrites m v) (live : Cursor v k (p + (d-k)) (accum w x (d-k))) :
    Scanning p w x k v := by
  refine ⟨⟨(fr 21 (by decide)).trans s.consts.bias, (fr 22 (by decide)).trans s.consts.base,
    (fr 203 (by decide)).trans s.consts.one⟩, ?_, live⟩
  exact fun i => (fr _ (by rw [mem_inner]; omega)).trans (s.row i)

theorem Scanning.control (s : Scanning p w x j m) (high : 256 < p) :
    Scanning p w x j (m.update ctl 1) := by
  have ctrl : ctl ∈ innerWrites := by decide
  apply s.next high ((SameOutside.refl _ m).update ctrl 1)
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl,
    s.live.ptr, s.live.acc, s.live.count]

theorem Scanning.round (s : Scanning p w x (j+1) m) (high : 256 < p) (last : p+d ≤ W.hi)
    (hx : Edge.Fits w x) (wide : wordWidth w d ≤ (W.env 0).width) (hj : j < d) :
    ∃ v, ExactRun W (block hornerOps) m v 6 innerWrites ∧ Scanning p w x j v := by
  let i : Fin d := ⟨d-(j+1), by omega⟩
  have idx : d-j = i.val+1 := by dsimp [i]; omega
  have wk : keyBits w d ≤ (W.env 0).width := by unfold wordWidth at wide; omega
  have wr : w+2 ≤ (W.env 0).width := by unfold wordWidth at wide; omega
  have lo : 256 < p + i.val := by omega
  have hi : p + i.val < W.hi := by omega
  obtain ⟨v, path, cur⟩ := horner_exact lo hi (by omega : j < W.hi) s.consts s.live
    (s.row i) (hx i) wr ((accum_width hx i.isLt.le).trans wk) ((product_width hx i).trans wk)
  refine ⟨v, path, s.next high path.frame ?_⟩
  rw [idx, accum_step, ← Nat.add_assoc]
  exact cur

/-- Exactly d reads and forward pointer increments, with no speculative
load at the exclusive end. A zero dimension immediately takes the exit. -/
theorem row_exact (high : 256 < p) (last : p+d ≤ W.hi) (hx : Edge.Fits w x)
    (wide : wordWidth w d ≤ (W.env 0).width) (c : Constants m w)
    (row : Edge.RowAt m p x) (cur : Cursor m d p 0) :
    ∃ v, ExactRun W rowText m v (rowTicks d) innerWrites ∧ Cursor v 0 (p+d) (key w x) := by
  have start : Scanning p w x d m := ⟨c, row, by simpa [accum] using cur⟩
  have room : 256 < W.hi := by omega
  obtain ⟨v, path, done, _⟩ := ExactRun.countdown (r := 23) (b := block hornerOps)
    (I := Scanning p w x) (ticks := 6) room (by decide) (by omega : d ≤ W.hi)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control high)
    (fun _ _ hj inv => inv.round high last hx wide hj) start
  exact ⟨v, path, by simpa [key] using done.live⟩

#print axioms horner_exact
#print axioms row_exact

end CVPRelease.PackRows
