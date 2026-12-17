import ExactCVP.ReleaseShiftBlockScan

/-! # Second pass, one physical load, affine translation, store and maximum update -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {p q N w d a : ℕ} {A : HighBits.Edge N}

structure Pair (W : Window) (p q N : ℕ) : Prop where
  src : Region W p N
  dst : Region W q N
  sep : Disjoint (rg p (N*N)) (rg q (N*N))

/-- Register 32 gives the weight of the row digit. -/
structure Params (p q : ℕ) (A : HighBits.Edge N) (d : ℕ) (m : Memory) : Prop where
  src : Source p A m
  dst : m 31 = (q : ℤ)
  factor : m 32 = (d : ℤ)

structure Encoder (p q : ℕ) (A : HighBits.Edge N) (d : ℕ) (m : Memory) : Prop extends
    Params p q A d m where
  cube : m 33 = ((N^3 : ℕ) : ℤ)
  least : m 34 = edgeMin A

def paintInit : Ops := [.mul r[20] r[210] r[210], .mul r[33] r[20] r[210]]

def translateOps : Ops :=
  [.sub r[23] r[23] r[34], .mul r[23] r[33] r[23],
   .ediv r[26] r[20] r[210], .mul r[26] r[26] r[32], .add r[23] r[23] r[26]]

def storeOps : Ops := [.add r[29] r[31] r[20], .store r[29] r[23]]

def cellText : Text :=
  .seq (block readOps) (.seq (block translateOps)
    (.seq (block storeOps) (maxText r[35] r[23])))

def paintText : Text := .seq (block paintInit) (.whilePos r[20] cellText)

def cellWrites (r : ℕ) : Finset ℕ := insert r (insert 35 Edge.controlWrites)
def paintWrites (q N : ℕ) : Finset ℕ := insert 33 (insert 35 (Edge.tileWrites q N))

theorem mem_paintWrites {r : ℕ} : r ∈ paintWrites q N ↔
    r = 33 ∨ r = 35 ∨ ((20 ≤ r ∧ r < 30) ∨ r = 256) ∨ (q ≤ r ∧ r < q + N*N) := by
  rw [paintWrites, Finset.mem_insert, Finset.mem_insert, Edge.mem_tileWrites]

theorem cell_sub (q : ℕ) (k : Fin (N*N)) : cellWrites (q+k.val) ⊆ paintWrites q N := by
  intro r h
  rw [cellWrites, Finset.mem_insert, Finset.mem_insert, Edge.mem_controlWrites] at h
  rw [mem_paintWrites]
  omega

theorem Params.scan (h : Params p q A d m) (l : Region W p N) (fr : SameOutside scanWrites m u) :
    Params p q A d u :=
  ⟨h.src.keep l fr, (fr 31 (by rw [mem_scanWrites]; omega)).trans h.dst,
    (fr 32 (by rw [mem_scanWrites]; omega)).trans h.factor⟩

theorem Params.paint (h : Params p q A d m) (l : Pair W p q N)
    (fr : SameOutside (paintWrites q N) m u) : Params p q A d u := by
  have lo := l.dst.high
  refine ⟨⟨(fr 210 (by rw [mem_paintWrites]; omega)).trans h.src.dim,
    (fr 30 (by rw [mem_paintWrites]; omega)).trans h.src.ptr, ?_⟩,
    (fr 31 (by rw [mem_paintWrites]; omega)).trans h.dst,
    (fr 32 (by rw [mem_paintWrites]; omega)).trans h.factor⟩
  intro i j
  have mem := Edge.row_mem p i j
  have free := Finset.disjoint_left.mp l.sep mem
  rw [mem_rg] at free
  have := l.src.high
  exact (fr _ (by rw [mem_paintWrites]; omega)).trans (h.src.table i j)

theorem Encoder.scratch (h : Encoder p q A d m) (l : Region W p N)
    (fr : SameOutside Edge.controlWrites m u) : Encoder p q A d u := by
  refine ⟨h.toParams.scan l (frame_mono fr (Finset.subset_insert ..)), ?_, ?_⟩
  · exact (fr 33 (by rw [Edge.mem_controlWrites]; omega)).trans h.cube
  · exact (fr 34 (by rw [Edge.mem_controlWrites]; omega)).trans h.least

theorem translate_run (k : Fin (N*N)) (room : 256 < W.hi)
    (h : Encoder p q A d m) (count : m 20 = (k.val : ℤ)) (v : m 23 = A k.divNat k.modNat)
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N)
    (wide : edgeWidth w N ≤ (W.env 0).width) (bound : N*N ≤ W.hi) :
    Checked W (block translateOps) m 5 Edge.controlWrites
      (fun u => u 20 = (k.val : ℤ) ∧ u 23 = (digit A d k.divNat k.modNat : ℤ)) := by
  obtain ⟨delta, prod, low⟩ := partial_bits fits hd k.divNat k.modNat
  have wx := fits k.divNat k.modNat
  have wm := min_bits (Nat.zero_lt_of_lt k.divNat.isLt) fits
  have wd : addressBits d ≤ (W.env 0).width := address_word (hd.trans bound)
  have wn : addressBits N ≤ (W.env 0).width := address_word ((Nat.le_mul_self N).trans bound)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (k.isLt.le.trans bound)
  have wi : addressBits k.divNat.val ≤ (W.env 0).width :=
    address_word (k.divNat.isLt.le.trans ((Nat.le_mul_self N).trans bound))
  have cube := cube_bits N
  have div := (Edge.pair_arithmetic k).2.1
  rw [Nat.cast_pow] at cube prod
  rw [← div] at low
  have wdiv : bits ((k.val : ℤ) / N) ≤ (W.env 0).width := div.symm ▸ wi
  have dim := dim_size N
  unfold edgeWidth at wide
  refine Checked.block translateOps ?_ ?_ ?_
  · simp [translateOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.src.dim, count, v, h.factor, h.cube, h.least,
      wd, wn, wk]
    omega
  · simp [translateOps, writesIn, Named.Op.lower, Op.writeAddress, Edge.mem_controlWrites]
  · simp [translateOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.src.dim, count, v, h.factor, h.cube, h.least, digit_cast]

theorem store_run (k : Fin (N*N)) (l : Region W q N)
    (dst : m 31 = (q : ℤ)) (count : m 20 = (k.val : ℤ))
    {z : ℤ} (v : m 23 = z) (wz : bits z ≤ (W.env 0).width) :
    Checked W (block storeOps) m 2 {29, q+k.val} (fun u => u (q+k.val) = z) := by
  obtain ⟨lo, hi⟩ := l.slot k
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (i := k.val) (by omega)
  have addr : bits ((q : ℤ) + k.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((q : ℤ) + k.val).toNat = q + k.val := by omega
  refine Checked.block storeOps ?_ ?_ ?_
  · simp [storeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dst, count, v, wz, wq, wk, addr, eff]
    omega
  · simp [storeOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      dst, count, eff]
  · simp [storeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dst, count, v, eff]

def cellTicks : ℕ := 4 + (5 + (2 + 9))

/-- Exactly one high cell is in the prefix write set of a round. -/
theorem cell_run (k : Fin (N*N)) (l : Pair W p q N) (h : Encoder p q A d m)
    (c : m 20 = ((k.val+1 : ℕ) : ℤ)) (peak : m 35 = (a : ℤ))
    (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (wa : a.size ≤ edgeWidth w N)
    (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W cellText m cellTicks (cellWrites (q+k.val)) (fun u =>
      u 20 = (k.val : ℤ) ∧ u (q+k.val) = (digit A d k.divNat k.modNat : ℤ) ∧
      u 35 = ((max a (digit A d k.divNat k.modNat) : ℕ) : ℤ)) := by
  let z := digit A d k.divNat k.modNat
  have wz : bits (z : ℤ) ≤ edgeWidth w N := digit_bits fits hd _ _
  have sub : Edge.controlWrites ⊆ cellWrites (q+k.val) :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have read := read_run k l.src h.src c fits (by unfold edgeWidth at wide; omega)
  have r : Checked W (block readOps) m 4 (cellWrites (q+k.val)) (fun s =>
      Encoder p q A d s ∧ s 20 = (k.val : ℤ) ∧ s 23 = A k.divNat k.modNat ∧ s 35 = (a : ℤ)) :=
    read.mono sub le_rfl fun _ fr v => ⟨h.scratch l.src fr, v.1, v.2,
      (fr 35 (by rw [Edge.mem_controlWrites]; omega)).trans peak⟩
  refine r.seq_same (j := 5+(2+9)) ?_
  rintro s _ ⟨enc,sc,sv,sp⟩
  have trans := translate_run k l.src.room enc sc sv fits hd (by omega) l.src.count
  have t : Checked W (block translateOps) s 5 (cellWrites (q+k.val)) (fun u =>
      u 31 = (q : ℤ) ∧ u 20 = (k.val : ℤ) ∧ u 23 = (z : ℤ) ∧ u 35 = (a : ℤ)) :=
    trans.mono sub le_rfl fun _ fr v => ⟨(fr 31 (by rw [Edge.mem_controlWrites]; omega)).trans enc.dst,
      v.1, v.2, (fr 35 (by rw [Edge.mem_controlWrites]; omega)).trans sp⟩
  refine t.seq_same (j := 2+9) ?_
  rintro u _ ⟨dst,uc,uv,up⟩
  have lo := (l.dst.slot k).1
  have put := store_run k l.dst dst uc uv (wz.trans (by omega))
  have subp : ({29, q+k.val} : Finset ℕ) ⊆ cellWrites (q+k.val) := by
    intro b hb
    simp only [cellWrites, Finset.mem_insert, Finset.mem_singleton, Edge.mem_controlWrites] at hb ⊢
    omega
  have stored : Checked W (block storeOps) u 2 (cellWrites (q+k.val)) (fun v =>
      v (q+k.val) = (z : ℤ) ∧ v 20 = (k.val : ℤ) ∧ v 23 = (z : ℤ) ∧ v 35 = (a : ℤ)) :=
    put.mono subp le_rfl fun _ fr e => ⟨e,
      (fr 20 (by simp; omega)).trans uc, (fr 23 (by simp; omega)).trans uv,
      (fr 35 (by simp; omega)).trans up⟩
  refine stored.seq_same (j := 9) ?_
  rintro v _ ⟨vz,vc,vv,vp⟩
  have cmp := max_run (a := r[35]) (b := r[23]) l.src.room (by decide) vp vv wa wz wide
  refine cmp.mono ?_ le_rfl ?_
  · intro b hb
    simp only [cellWrites, cmpWrites, Finset.mem_insert, Finset.mem_singleton,
      Edge.mem_controlWrites] at hb ⊢
    omega
  · intro y fr out
    exact ⟨(fr 20 (by decide)).trans vc, (fr _ (by simp [cmpWrites]; omega)).trans vz,
      by simpa [z] using out⟩

#print axioms cellText
#print axioms cell_run

end CVPRelease.ShiftBlock
