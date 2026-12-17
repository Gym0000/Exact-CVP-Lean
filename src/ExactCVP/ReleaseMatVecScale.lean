import ExactCVP.ReleaseMatVecGather

/-! # In-place division by the common gcd and signed rescaling -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

variable {W : Window} {s u : Memory} {p q r m n w B k : ℕ} {a e : ℤ} {v : Vec m}

def scaleInit : Ops :=
  [.mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨23, by decide⟩ ⟨215, by decide⟩ ⟨23, by decide⟩]

def scaleOps : Ops :=
  [.ediv ⟨25, by decide⟩ ⟨25, by decide⟩ ⟨22, by decide⟩,
   .mul ⟨25, by decide⟩ ⟨23, by decide⟩ ⟨25, by decide⟩,
   .store ⟨24, by decide⟩ ⟨25, by decide⟩]

def scaleBody : Text := .seq (block fetchOps) (block scaleOps)

def scalePass : Text := .seq (block scaleInit) (.whilePos ⟨21, by decide⟩ scaleBody)

def clearGcd : Ops := [.const ⟨22, by decide⟩ 0]
def normalizeText : Text := .seq gatherText
  (.whilePos ⟨22, by decide⟩ (.seq scalePass (block clearGcd)))

def scaled (a : ℤ) (v : Vec m) : Vec m :=
  fun i => a * (v i / (tailGcd v 0 : ℤ))

theorem sign_bits (h : Sign v k e) (a : ℤ) : bits (a * e) = bits a := by
  change (a*e).natAbs.size = a.natAbs.size
  rcases h.unit with rfl | rfl <;> simp

theorem div_bits (z g : ℤ) : bits (z / g) ≤ bits z :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs z g)

theorem scaled_bits (ha : bits a ≤ w) (hv : Fits B v) : Fits (w+B) (scaled a v) := by
  intro i
  exact (bits_mul_bound ..).trans (Nat.add_le_add ha ((div_bits ..).trans (hv i)))

structure Scaling (r : ℕ) (a : ℤ) (v : Vec m) (k : ℕ) (s : Memory) : Prop where
  one : s 20 = 1
  count : s 21 = (k : ℤ)
  gcd : s 22 = (tailGcd v 0 : ℤ)
  factor : s 23 = a
  base : s 214 = (r : ℤ)
  data : ∀ i : Fin m, s (r+i.val) = if i.val < k then v i else scaled a v i

theorem Scaling.ctrl (h : Scaling r a v k s) (hr : 256 < r) :
    Scaling r a v k (s.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [eq, Finsupp.update_apply] using h.one
  · simpa [eq, Finsupp.update_apply] using h.count
  · simpa [eq, Finsupp.update_apply] using h.gcd
  · simpa [eq, Finsupp.update_apply] using h.factor
  · simpa [eq, Finsupp.update_apply] using h.base
  intro i
  have ne : r+i.val ≠ ctl := by omega
  simp [Finsupp.update_apply, ne, h.data i]

theorem scale_store (lay : Layout W p q r m n) (i : Fin m)
    (ptr : s 24 = ((r+i.val : ℕ) : ℤ)) (val : s 25 = v i)
    (gcd : s 22 = (tailGcd v 0 : ℤ)) (fac : s 23 = a)
    (hv : Fits B v) (ha : bits a ≤ w) (width : w+B ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block scaleOps) s u 3 {25, r+i.val} ∧ u (r+i.val) = scaled a v i := by
  obtain ⟨lo, hi⟩ := lay.slot i
  have addr : bits ((r : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((r : ℤ) + i.val).toNat = r + i.val := by omega
  have wg : addressBits (tailGcd v 0) ≤ B := tailGcd_bits hv _
  have wz := hv i
  have wd := div_bits (v i) (tailGcd v 0)
  have wp := scaled_bits ha hv i
  unfold scaled at wp
  have safe : safeBlock W scaleOps s := by
    simp [scaleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, val, gcd, fac, addr, eff]
    omega
  have wr : writesIn {25, r+i.val} scaleOps s := by
    simp [scaleOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      ptr, eff]
  refine ⟨_, ExactRun.ofBlock scaleOps safe wr, ?_⟩
  simp [scaleOps, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, ptr, val,
    gcd, fac, eff, scaled]

theorem Scaling.round (lay : Layout W p q r m n) (i : Fin m) (h : Scaling r a v (i.val+1) s)
    (hv : Fits B v) (ha : bits a ≤ w) (width : w+B ≤ (W.env 0).width) :
    ∃ u, ExactRun W scaleBody s u 6 (loopWrites r m) ∧ Scaling r a v i.val u := by
  have data : s (r+i.val) = v i := by simp [h.data]
  obtain ⟨t, load, count, ptr, val⟩ := fetch_exact lay i h.base h.one h.count data
    ((hv i).trans (by omega))
  obtain ⟨u, put, stored⟩ := scale_store lay i ptr val
    ((load.frame 22 (by decide)).trans h.gcd) ((load.frame 23 (by decide)).trans h.factor)
    hv ha width
  have sub : controlWrites ⊆ cellWrites (r+i.val) := Finset.subset_insert ..
  have putSub : ({25, r+i.val} : Finset ℕ) ⊆ cellWrites (r+i.val) :=
    Finset.insert_subset (sub (by decide)) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have cell := (load.enlarge ((show fetchWrites ⊆ controlWrites by decide).trans sub)).seq
    (put.enlarge putSub)
  have high := (lay.slot i).1
  have keep (j : ℕ) (lt : j < 25) : u j = t j := put.frame _ (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨u, cell.enlarge (slot_sub r i),
    (keep 20 (by decide)).trans ((load.frame 20 (by decide)).trans h.one),
    (keep 21 (by decide)).trans count,
    (keep 22 (by decide)).trans ((load.frame 22 (by decide)).trans h.gcd),
    (keep 23 (by decide)).trans ((load.frame 23 (by decide)).trans h.factor),
    (cell.frame 214 (by rw [cellWrites, Finset.mem_insert, mem_controlWrites]; omega)).trans h.base, ?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    simpa using stored
  have diff : i.val ≠ j.val := fun he => eq (Fin.ext he.symm)
  have free : r+j.val ∉ cellWrites (r+i.val) := by
    rw [cellWrites, Finset.mem_insert, mem_controlWrites]
    have := lay.outputHigh
    omega
  rw [cell.frame _ free, h.data]
  split_ifs <;> first | rfl | omega

theorem scale_exact (lay : Layout W p q r m n) (rows : s 210 = (m : ℤ))
    (fac : s 215 = a) (h : Gather r v 0 s) (hv : Fits B v)
    (ha : bits a ≤ w) (width : w+B ≤ (W.env 0).width) :
    ∃ u, ExactRun W scalePass s u (2+(m*(6+3)+3)) (loopWrites r m) ∧
      RowAt u r (scaled (a*s 23) v) := by
  have room := lay.room
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.rows
  have ws : bits (s 23) ≤ (W.env 0).width := by
    rcases h.sign.unit with ht | ht <;> rw [ht] <;> exact w1
  have safe : safeBlock W scaleInit s := by
    simp [scaleInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, rows, h.one, fac, wm, w1, ws]
    omega
  have wr : writesIn controlWrites scaleInit s := by
    simp [scaleInit, writesIn, Named.Op.lower, Op.writeAddress, mem_controlWrites]
  have init := ExactRun.ofBlock scaleInit safe wr
  have start : Scaling r (a*s 23) v m (evalBlock scaleInit s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [scaleInit, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, h.one]
    · simp [scaleInit, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, h.one, rows]
    · simp [scaleInit, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, h.gcd]
    · simp [scaleInit, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, fac]
    · exact (init.frame 214 (by decide)).trans h.base
    · intro i
      rw [ite_eq_left i.isLt]
      exact keep_row lay.outputHigh h.data init.frame i
  have bound : bits (a*s 23) ≤ w := (sign_bits h.sign a).trans_le ha
  obtain ⟨u, loop, done, _⟩ := ExactRun.countdown (r := 21) (I := Scaling r (a*s 23) v)
    (b := scaleBody) (ticks := 6) lay.room (loop_ctrl r m) lay.rows
    (fun _ _ inv => inv.count) (fun _ _ inv => inv.ctrl lay.outputHigh)
    (fun j _ hj inv => Scaling.round lay ⟨j, hj⟩ inv hv bound width) start
  exact ⟨u, (init.enlarge Finset.subset_union_left).seq loop,
    fun i => by simpa using done.data i⟩

#print axioms normalizeText
#print axioms scale_exact

end CVPRelease.MatVec
