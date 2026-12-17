import ExactCVP.ReleaseWarmTargetsBlocks

/-! # The physical column loop, with a width bound indexed by the completed prefix -/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

variable {W : Window} {s z : Mem} {p a k n b : ℕ} {v : Fin n → ℚ} {w : Fin n → Bool}

theorem fits_mono {q : ℚ} (h : Fits b q) (le : b ≤ k) : Fits k q :=
  ⟨h.1.trans le, h.2.trans le⟩

theorem in_env (h : width n b ≤ W.width) : width n b ≤ (W.env 0).width :=
  h.trans (env_width _)

theorem input_env (h : width n b ≤ W.width) : b ≤ (W.env 0).width :=
  le_trans (by unfold width; omega : b ≤ width n b) (in_env h)

theorem fold_keep (fr : SameOutside folding s z) (i : ℕ) (hi : 257 < i) : z i = s i :=
  fr i (by rw [mem_folding]; omega)

structure Scanning (p a b : ℕ) (v : Fin n → ℚ) (w : Fin n → Bool) (k : ℕ) (s : Mem) : Prop where
  matrix : ArrayAt s a v
  tape : TapeRAM.Resident s p w
  one : s 25 = 1
  data : s 202 = ((a+2*(n-k) : ℕ) : ℤ)
  bit : s 26 = ((p+(n-k) : ℕ) : ℤ)
  count : s 27 = (k : ℤ)
  acc : Acc b (n-k) (selected v w (n-k)) (s 20) (s 21)

theorem Scanning.stable (h : Scanning p a b v w k s) (ha : 257 < a) (hp : 257 < p) :
    Scanning p a b v w k (s.update ctl 1) := by
  refine ⟨h.matrix.keep (fun _ lo _ => OutStream.transfer_keep _ (by omega)),
    fun i => (OutStream.transfer_keep _ (by omega)).trans (h.tape i), ?_, ?_, ?_, ?_, ?_⟩
  · exact (OutStream.transfer_keep _ (by decide)).trans h.one
  · exact (OutStream.transfer_keep _ (by decide)).trans h.data
  · exact (OutStream.transfer_keep _ (by decide)).trans h.bit
  · exact (OutStream.transfer_keep _ (by decide)).trans h.count
  · rw [OutStream.transfer_keep _ (by decide : 20 ≠ 256),
      OutStream.transfer_keep _ (by decide : 21 ≠ 256)]
    exact h.acc

theorem column_runs (ha : 257 < a) (hp : 257 < p)
    (ma : a+2*n ≤ W.hi) (mp : p+n ≤ W.hi)
    (wide : width n b ≤ W.width) (fields : ∀ i, Fits b (v i))
    (hk : k < n) (h : Scanning p a b v w (k+1) s) :
    Runs W column s 13 folding (Scanning p a b v w k) := by
  let i : Fin n := ⟨n-(k+1), by omega⟩
  have next : n-k = i.val+1 := by dsimp [i]; omega
  have ptr : s 202 = ((a+2*i.val : ℕ) : ℤ) := h.data
  have tap : s 26 = ((p+i.val : ℕ) : ℤ) := h.bit
  obtain ⟨u, load, num, den, advance⟩ := fetch_trace (W := W) r[202] (by decide)
    (by omega) (by omega) ptr h.one (h.matrix i) (fits_mono (fields i) (input_env wide))
  have loadFrame : SameOutside {22,23,202} s u := load.frame
  have keep (j : ℕ) (h1 : j ≠ 22) (h2 : j ≠ 23) (h3 : j ≠ 202) : u j = s j :=
    loadFrame j (by simp [h1, h2, h3])
  obtain ⟨r, read, digit, step, count⟩ := bit_trace (W := W) (k := k) (p := p+i.val)
    (by omega) (by omega) (by omega) ((keep 26 (by decide) (by decide) (by decide)).trans tap)
    ((keep 27 (by decide) (by decide) (by decide)).trans h.count)
    ((keep 25 (by decide) (by decide) (by decide)).trans h.one)
    ((keep _ (by omega) (by omega) (by omega)).trans (h.tape i))
  rw [decode] at digit
  have sz : accBits (i.val+1) b ≤ (W.env 0).width :=
    (acc_mono i.isLt b).trans (le_trans (by unfold width halfBits; omega) (in_env wide))
  have acc : Acc b i.val (selected v w i.val) (s 20) (s 21) := h.acc
  obtain ⟨z, cross, value⟩ := cross_trace (s := r) (by omega) sz acc (fields i) (digit_bits w i)
    ((read.frame 20 (by simp)).trans (loadFrame _ (by simp)))
    ((read.frame 21 (by simp)).trans (loadFrame _ (by simp)))
    ((read.frame 22 (by simp)).trans num) ((read.frame 23 (by simp)).trans den) digit
  have path : Trace W folding column s z 13 :=
    (load.mono (by simp [Finset.insert_subset_iff, mem_folding])).seq
      ((read.mono (by simp [Finset.insert_subset_iff, mem_folding])).seq (cross.mono (by simp [Finset.insert_subset_iff, mem_folding])))
  refine ⟨z, 13, path.steps, le_rfl, ?_, path.frame, path.writes⟩
  refine ⟨h.matrix.keep (fun _ lo _ => fold_keep path.frame _ (by omega)),
    fun j => (fold_keep path.frame _ (by omega)).trans (h.tape j), ?_, ?_, ?_, ?_, ?_⟩
  · exact (cross.frame _ (by simp)).trans ((read.frame _ (by simp)).trans
      ((loadFrame _ (by simp)).trans h.one))
  · rw [cross.frame 202 (by simp), read.frame 202 (by simp), advance, next]
    omega
  · rw [cross.frame 26 (by simp), step, next]
    omega
  · exact (cross.frame 27 (by simp)).trans count
  · rw [next, selected_step]
    exact value

/-- Starting with arbitrary scratch, read the actual row and the same resident
tape in order. A zero column count still initializes and exits the loop. -/
theorem fold_runs (ha : 257 < a) (hp : 257 < p)
    (ma : a+2*n ≤ W.hi) (mp : p+n ≤ W.hi)
    (wide : width n b ≤ W.width) (fields : ∀ i, Fits b (v i))
    (args : TapeRAM.Args s p n) (ptr : s 202 = (a : ℤ))
    (src : ArrayAt s a v) (tape : TapeRAM.Resident s p w) :
    Runs W foldRow s (foldTicks n) folding (fun z =>
      z 202 = ((a+2*n : ℕ) : ℤ) ∧ Acc b n (selected v w n) (z 20) (z 21)) := by
  obtain ⟨u, seed, zero, den, one, cur, cnt⟩ := seed_trace (by omega) mp args
  have path := seed.mono (show temps ⊆ folding from Finset.subset_union_left)
  have init : Scanning p a b v w n u := by
    refine ⟨src.keep (fun _ lo _ => fold_keep path.frame _ (by omega)),
      fun i => (fold_keep path.frame _ (by omega)).trans (tape i), one, ?_, ?_, cnt, ?_⟩
    · simpa using (seed.frame 202 (by simp)).trans ptr
    · simpa using cur
    · rw [Nat.sub_self, selected_zero, zero, den]
      exact start _
  have loop : Runs W scan u (n*(13+3)+3) folding (Scanning p a b v w 0) :=
    Runs.countdown (r := r[27]) (I := Scanning p a b v w)
      (by change 256 < W.hi; omega) (Finset.mem_union_left _ ctl_mem_temps) (by omega) init
      (fun _ _ h => h.count) (fun _ _ h => h.stable ha hp)
      (fun _ _ => column_runs ha hp ma mp wide fields)
  have setup : Runs W (block seedOps) s 5 folding (fun z => z = u) :=
    ⟨u, 5, path.steps, le_rfl, rfl, path.frame, path.writes⟩
  apply setup.seq_same
  rintro _ _ rfl
  exact loop.result fun _ _ h => ⟨h.data, h.acc⟩

#print axioms column_runs
#print axioms fold_runs

end CVPRelease.WarmTargets
