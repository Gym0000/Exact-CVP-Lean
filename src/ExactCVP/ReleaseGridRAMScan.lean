import ExactCVP.ReleaseGridRAMCompare

/-! # One descending physical pass over the signed row-major words -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {m n g p d j : ℕ} {xs : List ℤ}

/-- The two dimension registers and the two high pointers are the entire ABI.
The pair count is computed by the text. -/
structure Args (m n p d : ℕ) (s : Memory) : Prop where
  rows : s 210 = (m : ℤ)
  cols : s 213 = (n : ℤ)
  src : s 211 = (p : ℤ)
  dest : s 212 = (d : ℤ)

def startOps : Ops :=
  [.mul r[33] r[210] r[213], .add r[33] r[33] r[33],
   .const r[24] 0, .const r[37] 1]

def fetchOps : Ops :=
  [.sub r[33] r[33] r[37], .add r[34] r[211] r[33], .load r[20] r[34]]

def scanBody : Text := .seq (block fetchOps) (.seq measure maxText)

def scanText : Text := .seq (block startOps) (.whilePos r[33] scanBody)

def scanWrites : Finset ℕ := {20,21,22,23,24,33,34,37,256}

def scanTicks (m n g : ℕ) := 4 + (2*(m*n) * (7*g+29) + 3)

theorem mem_scan {a : ℕ} : a ∈ scanWrites ↔
    (20 ≤ a ∧ a ≤ 24) ∨ a = 33 ∨ a = 34 ∨ a = 37 ∨ a = 256 := by
  simp only [scanWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem scan_frame (high : 257 < p) (data : WordsAt s p xs) (fr : SameOutside scanWrites s u) :
    WordsAt u p xs := by
  apply wordsAt_frame data fr
  apply Finset.disjoint_left.mpr
  intro a h k
  rw [mem_scan] at h
  rw [mem_rg] at k
  omega

/-- At counter j the suffix starting at j has already been accounted for. -/
structure Reading (p : ℕ) (xs : List ℤ) (j : ℕ) (s : Memory) : Prop where
  data : WordsAt s p xs
  src : s 211 = (p : ℤ)
  one : s 37 = 1
  left : s 33 = (j : ℤ)
  acc : s 24 = (widest (xs.drop j) : ℤ)

theorem Reading.control (high : 257 < p) (h : Reading p xs j s) :
    Reading p xs j (s.update ctl 1) := by
  refine ⟨scan_frame high h.data ((SameOutside.refl scanWrites s).update (by decide) 1),
    ?_, ?_, ?_, ?_⟩ <;>
    simp [show ctl = 256 from rfl, Finsupp.update_apply, h.src, h.one, h.left, h.acc]

theorem start_run (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (fit : m+n ≤ (W.env 0).width) (args : Args m n p d s)
    (len : xs.length = 2*(m*n)) (data : WordsAt s p xs) :
    Runs W (block startOps) s 4 scanWrites (Reading p xs xs.length) := by
  have wm := Setup.size_self m
  have wn := Setup.size_self n
  have wp : bits ((m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have path : Runs W (block startOps) s 4 scanWrites
      (fun v => v 37 = 1 ∧ v 33 = (xs.length : ℤ) ∧ v 24 = 0) := by
    refine Runs.block startOps ?_ ?_ ?_
    · simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, args.rows, args.cols, wp, wo,
        addressBits, FasterSVP.RAM.bitsN, show bits (0:ℤ) = 0 from rfl]
      omega
    · simp [startOps, writesIn, Named.Op.lower, writeAddress, scanWrites]
    · simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, args.rows,
        args.cols, len, two_mul]
  apply path.result
  rintro v fr ⟨one, left, acc⟩
  exact ⟨scan_frame high data fr, (fr 211 (by decide)).trans args.src, one, left,
    by simp [widest, acc]⟩

theorem fetch_exact (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (hj : j < xs.length) (fit : bits xs[j] ≤ (W.env 0).width)
    (h : Reading p xs (j+1) s) :
    ∃ v, Edge.ExactRun W (block fetchOps) s v 3 {20,33,34} ∧ v 33 = (j : ℤ) ∧ v 20 = xs[j] := by
  have eq := wordsAt_get h.data j hj
  have one : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have base : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wc : bits ((j:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wi : addressBits j ≤ (W.env 0).width := address_word (i := j) (by omega)
  have wa : bits ((p:ℤ)+j) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((p:ℤ)+j).toNat = p+j := by omega
  have ne₁ : p+j ≠ 33 := by omega
  have ne₂ : p+j ≠ 34 := by omega
  have safe : safeBlock W fetchOps s := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.src, h.one, h.left, eff, ne₁, ne₂,
      eq, one, base, wc, wi, wa, fit]
    omega
  have wr : writesIn {20,33,34} fetchOps s := by
    simp [fetchOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Edge.ExactRun.ofBlock fetchOps safe wr, ?_⟩
  simp [fetchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.src, h.one,
      h.left, eff, ne₁, ne₂, eq]

theorem fetch_run (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (hj : j < xs.length) (fit : bits xs[j] ≤ (W.env 0).width)
    (h : Reading p xs (j+1) s) :
    Runs W (block fetchOps) s 3 {20,33,34} (fun v => v 33 = (j : ℤ) ∧ v 20 = xs[j]) := by
  obtain ⟨v, path, out⟩ := fetch_exact high top hj fit h
  exact path.runs out

theorem scan_round (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (fit : g+2 ≤ (W.env 0).width) (bound : widest xs ≤ g)
    (hj : j < xs.length) (h : Reading p xs (j+1) s) :
    Runs W scanBody s (7*g+26) scanWrites (Reading p xs j) := by
  have room : 256 < W.hi := by omega
  have wz := widest_le.mp bound _ (List.getElem_mem hj)
  have wa : widest (xs.drop (j+1)) ≤ g :=
    widest_le.mpr fun z hz => widest_le.mp bound z (List.mem_of_mem_drop hz)
  have first := fetch_run high top hj (wz.trans (by omega)) h
  have path := first.seq fun v fv hv =>
    (measure_run room fit wz hv.2).seq fun _ fw hw =>
      (max_run room (by omega : g+1 ≤ (W.env 0).width) ((Setup.size_self _).trans wa)
        ((Setup.size_self _).trans wz)
        ((fw 24 (by decide)).trans ((fv 24 (by decide)).trans h.acc)) hw).result
          fun _ fu hu => And.intro ((fu 33 (by decide)).trans ((fw 33 (by decide)).trans hv.1)) hu
  apply path.mono (by decide) (by omega)
  rintro v fr ⟨left, acc⟩
  refine ⟨scan_frame high h.data (frame_mono fr (by decide)),
    (fr 211 (by decide)).trans h.src, (fr 37 (by decide)).trans h.one, left, ?_⟩
  rw [widest_step xs hj]
  exact acc

/-- Both signs and all zero cells are handled by the same fixed body. -/
theorem scan_run (A : Basis m n) (high : 257 < p) (top : p+2*(m*n) ≤ W.hi)
    (fit : m+n+Grid.entryBits A+2 ≤ (W.env 0).width) (args : Args m n p d s)
    (data : WordsAt s p (fields A)) :
    Runs W scanText s (scanTicks m n (Grid.entryBits A)) scanWrites
      (fun v => v 24 = (Grid.entryBits A : ℤ)) := by
  have endp : p+(fields A).length ≤ W.hi := by rwa [fields_length]
  have start := start_run high endp (by omega : m+n ≤ (W.env 0).width) args (fields_length A) data
  have path := start.seq_same fun _ _ h =>
    Runs.countdown (r := r[33]) (I := Reading p (fields A)) (by change 256 < W.hi; omega)
      (by decide) (by omega) h (fun _ _ r => r.left) (fun _ _ => Reading.control high)
      (fun _ _ hj => scan_round high endp (by omega : Grid.entryBits A+2 ≤ (W.env 0).width)
        (fields_bits A).le hj)
  apply path.mono (Finset.Subset.refl _) ?_
  · intro v _ h
    simpa only [List.drop_zero, fields_bits] using h.acc
  · rw [fields_length, scanTicks, show 7*Grid.entryBits A+26+3 = 7*Grid.entryBits A+29 by omega]

end CVPRelease.GridRAM
