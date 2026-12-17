import ExactCVP.ReleaseMatVecSign

/-! # Read-only normalization scan over the newly written image -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

variable {W : Window} {s u : Memory} {p q r m n w B k : ℕ} {a e : ℤ} {v : Vec m}

def fetchOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨24, by decide⟩ ⟨214, by decide⟩ ⟨21, by decide⟩,
   .load ⟨25, by decide⟩ ⟨24, by decide⟩]

def gatherInit : Ops :=
  [.const ⟨20, by decide⟩ 1, .mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩,
   .const ⟨22, by decide⟩ 0, .const ⟨23, by decide⟩ 1]

def copyGcd : Ops := [.mul ⟨22, by decide⟩ ⟨25, by decide⟩ ⟨20, by decide⟩]

def gatherBody : Text := .seq (block fetchOps) (.seq signText (.seq euclid (block copyGcd)))
def gatherText : Text := .seq (block gatherInit) (.whilePos ⟨21, by decide⟩ gatherBody)

def fetchWrites : Finset ℕ := {21, 24, 25}

theorem fetch_exact (lay : Layout W p q r m n) (i : Fin m) (base : s 214 = (r : ℤ))
    (one : s 20 = 1) (count : s 21 = ((i.val+1 : ℕ) : ℤ))
    (data : s (r+i.val) = a) (wa : bits a ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block fetchOps) s u 3 fetchWrites ∧
      u 21 = (i.val : ℤ) ∧ u 24 = ((r+i.val : ℕ) : ℤ) ∧ u 25 = a := by
  obtain ⟨lo, hi⟩ := lay.slot i
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (i.isLt.trans_le lay.rows)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have addr : bits ((r : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((r : ℤ) + i.val).toNat = r + i.val := by omega
  have n21 : r+i.val ≠ 21 := by omega
  have n24 : r+i.val ≠ 24 := by omega
  have safe : safeBlock W fetchOps s := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, one, count, base, eff, n21, n24, data,
      wr, wi, wc, w1, addr, wa]
    omega
  have writesHere : writesIn fetchWrites fetchOps s := by
    simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress, fetchWrites]
  refine ⟨_, ExactRun.ofBlock fetchOps safe writesHere, ?_, ?_, ?_⟩ <;>
    simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      one, count, base, eff, n21, n24, data]

theorem copy_exact (room : 256 < W.hi) (one : s 20 = 1) (value : s 25 = a)
    (wa : bits a ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block copyGcd) s u 1 {22} ∧ u 22 = a := by
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W copyGcd s := by
    simp [copyGcd, safeBlock, safeOp, Named.Op.lower, Op.instruction, operands,
      memoryAddresses, one, value, w1, wa]
    omega
  have wr : writesIn {22} copyGcd s := by
    simp [copyGcd, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock copyGcd safe wr, ?_⟩
  simp [copyGcd, evalBlock, Op.eval, Named.Op.lower, one, value]

structure Gather (r : ℕ) (v : Vec m) (k : ℕ) (s : Memory) : Prop where
  one : s 20 = 1
  count : s 21 = (k : ℤ)
  base : s 214 = (r : ℤ)
  data : RowAt s r v
  gcd : s 22 = (tailGcd v k : ℤ)
  sign : Sign v k (s 23)

theorem keep_row (high : 256 < r) (row : RowAt s r v) (fr : SameOutside controlWrites s u) :
    RowAt u r v := fun i => (fr _ (by rw [mem_controlWrites]; omega)).trans (row i)

theorem Gather.ctrl (h : Gather r v k s) (high : 256 < r) : Gather r v k (s.update ctl 1) := by
  have fr := (SameOutside.refl controlWrites s).update (show ctl ∈ controlWrites by decide) 1
  refine ⟨?_, ?_, ?_, keep_row high h.data fr, ?_, ?_⟩ <;>
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.one, h.count, h.base, h.gcd, h.sign]

theorem Gather.round (lay : Layout W p q r m n) (i : Fin m) (h : Gather r v (i.val+1) s)
    (hv : Fits B v) (hw : B ≤ (W.env 0).width) :
    ∃ u l, ExactRun W gatherBody s u l controlWrites ∧ Gather r v i.val u ∧
      l + 12*credit B (tailGcd v i.val) ≤ 39 + 12*credit B (tailGcd v (i.val+1)) := by
  have wi := (hv i).trans hw
  obtain ⟨t, fetch, count, _, word⟩ := fetch_exact lay i h.base h.one h.count (h.data i) wi
  have o := (fetch.frame 20 (by decide)).trans h.one
  obtain ⟨y, j, sign, hj, mag, dir⟩ := sign_exact lay.room o word (fetch.frame 23 (by decide)) wi
  have pair : Pair y (v i).natAbs (tailGcd v (i.val+1)) :=
    ⟨(sign.frame 20 (by decide)).trans o, mag,
     (sign.frame 22 (by decide)).trans ((fetch.frame 22 (by decide)).trans h.gcd)⟩
  obtain ⟨z, k, g, result, cost⟩ := euclid_exact lay.room pair wi
    ((tailGcd_bits hv _).trans hw)
  rw [← tailGcd_step] at result
  obtain ⟨u, cp, final⟩ := copy_exact lay.room ((g.frame 20 (by decide)).trans pair.one)
    result ((tailGcd_bits hv i.val).trans hw)
  have path := (fetch.enlarge (show fetchWrites ⊆ controlWrites by decide)).seq
    ((sign.enlarge (show signWrites ⊆ controlWrites by decide)).seq
     ((g.enlarge (show gcdWrites ⊆ controlWrites by decide)).seq
      (cp.enlarge (show ({22} : Finset ℕ) ⊆ controlWrites by decide))))
  refine ⟨u, _, path, ⟨?_, ?_, (path.frame 214 (by decide)).trans h.base,
    keep_row lay.outputHigh h.data path.frame, final, ?_⟩, ?_⟩
  · exact (cp.frame 20 (by decide)).trans ((g.frame 20 (by decide)).trans pair.one)
  · rw [cp.frame 21 (by decide), g.frame 21 (by decide), sign.frame 21 (by decide), count]
  · rw [cp.frame 23 (by decide), g.frame 23 (by decide), dir]
    exact Sign.step i h.sign
  · have bound := euclid_cost (B := B) (hv i) cost
    rw [tailGcd_step v i]
    omega

theorem gather_loop (lay : Layout W p q r m n) (h : Gather r v k s) (hk : k ≤ m)
    (hv : Fits B v) (hw : B ≤ (W.env 0).width) :
    ∃ u l, ExactRun W (.whilePos 21 gatherBody) s u l controlWrites ∧ Gather r v 0 u ∧
      l ≤ 42*k + 3 + 12*credit B (tailGcd v k) := by
  have ctrl : ctl ∈ controlWrites := by decide
  induction k generalizing s with
  | zero =>
    have off : ¬0 < s 21 := by rw [h.count]; simp
    have wide : bits (s 21) ≤ (W.env 0).width := by rw [h.count]; exact Nat.zero_le _
    exact ⟨_, _, stopped (r := 21) lay.room ctrl off wide, h.ctrl lay.outputHigh, by omega⟩
  | succ k ih =>
    have on : 0 < s 21 := by rw [h.count]; omega
    have wide : bits (s 21) ≤ (W.env 0).width := by
      rw [h.count]
      exact address_word (hk.trans lay.rows)
    obtain ⟨t, j, body, next, charge⟩ := Gather.round lay ⟨k, hk⟩ h hv hw
    obtain ⟨u, l, tail, done, bound⟩ := ih (next.ctrl lay.outputHigh) (by omega)
    refine ⟨u, _, advance (r := 21) lay.room ctrl on wide body tail, done, ?_⟩
    dsimp only at charge
    omega

theorem gather_exact (lay : Layout W p q r m n) (rows : s 210 = (m : ℤ))
    (base : s 214 = (r : ℤ)) (row : RowAt s r v) (hv : Fits B v) (hw : B ≤ (W.env 0).width) :
    ∃ u l, ExactRun W gatherText s u l controlWrites ∧ Gather r v 0 u ∧ l ≤ 42*m+7+12*B := by
  have room := lay.room
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.rows
  have safe : safeBlock W gatherInit s := by
    simp [gatherInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, rows, w1, w0, wm]
    omega
  have wr : writesIn controlWrites gatherInit s := by
    simp [gatherInit, writesIn, Named.Op.lower, Op.writeAddress, mem_controlWrites]
  have init := ExactRun.ofBlock gatherInit safe wr
  have start : Gather r v m (evalBlock gatherInit s) := by
    refine ⟨?_, ?_, (init.frame 214 (by decide)).trans base,
      keep_row lay.outputHigh row init.frame, ?_, ?_⟩ <;>
      simp [gatherInit, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply,
        rows, tailGcd_start]
    exact ⟨Or.inl rfl, fun i hi => False.elim (by omega)⟩
  obtain ⟨u, l, loop, done, cost⟩ := gather_loop lay start le_rfl hv hw
  simp only [tailGcd_start, credit, ↓reduceIte] at cost
  exact ⟨u, _, init.seq loop, done, by change 4+l ≤ _; omega⟩

#print axioms gatherText
#print axioms gather_exact

end CVPRelease.MatVec
