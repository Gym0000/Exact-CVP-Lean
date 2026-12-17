import ExactCVP.ReleaseMoveCountModel

/-! # One physical scan for both sum and maximum of the signed field widths -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Traffic Reading widest readAt reads Args)
variable {W : Window} {s : Memory} {m n p d j w : ℕ} {xs : List ℤ}

def reset : Text := .atom (.const r[35] 0)
def collect : Text := .atom (.add r[35] r[35] r[21])
def body : Text :=
  .seq (block GridRAM.fetchOps) (.seq GridRAM.measure (.seq GridRAM.maxText collect))
def scan : Text :=
  .seq (.seq reset (block GridRAM.startOps)) (.whilePos r[33] body)
def scanWrites : Finset ℕ := insert 35 GridRAM.scanWrites
def scanTicks (m n w : ℕ) := 5 + (2*(m*n) * (7*w+30) + 3)

/-- Register 35 accounts for exactly the same suffix as register 24. -/
structure Acc (p : ℕ) (xs : List ℤ) (j : ℕ) (s : Memory) : Prop where
  read : Reading p xs j s
  sum : s 35 = (magnitude (xs.drop j) : ℤ)

theorem Acc.control (high : 257 < p) (h : Acc p xs j s) :
    Acc p xs j (s.update ctl 1) := by
  refine ⟨h.read.control high, ?_⟩
  simp [Finsupp.update_apply, show ctl = 256 from rfl, h.sum]

theorem collect_run {a b : ℕ} (room : 256 < W.hi)
    (wa : a ≤ (W.env 0).width) (wb : b ≤ (W.env 0).width)
    (va : s 35 = (a : ℤ)) (vb : s 21 = (b : ℤ)) :
    Runs W collect s 1 {35} (fun v => v 35 = ((a+b : ℕ) : ℤ)) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · have ha := Setup.size_self a
    have hb := Setup.size_self b
    simp [safeOp, Named.Op.lower, instruction, operands, memoryAddresses, va, vb,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [Named.Op.lower, writeAddress]
  · simp [Named.Op.lower, eval, Finsupp.update_apply, va, vb]

theorem initial_run (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (fit : m+n ≤ (W.env 0).width) (args : Args m n p d s)
    (len : xs.length = 2*(m*n)) (data : WordsAt s p xs) :
    Runs W (.seq reset (block GridRAM.startOps)) s 5 scanWrites (Acc p xs xs.length) := by
  have zero : Runs W reset s 1 {35} (fun v => v 35 = 0) := by
    apply Runs.atom
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
        show bits (0:ℤ) = 0 from rfl]
      omega
    · simp [Named.Op.lower, writeAddress]
    · simp [Named.Op.lower, eval, Finsupp.update_apply]
  have path := zero.seq fun v fr z =>
    (GridRAM.start_run high top fit
      (show Args m n p d v from ⟨(fr 210 (by decide)).trans args.rows,
        (fr 213 (by decide)).trans args.cols, (fr 211 (by decide)).trans args.src,
        (fr 212 (by decide)).trans args.dest⟩) len
      (wordsAt_frame data fr (by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        rw [mem_rg] at hb
        simp only [Finset.mem_singleton] at ha
        omega))).result fun _ f h => And.intro h ((f 35 (by decide)).trans z)
  apply path.mono (by decide) le_rfl
  rintro v _ ⟨h, hv⟩
  exact ⟨h, by simp [hv, magnitude]⟩

theorem body_traffic (high : 257 < p) (top : p+xs.length ≤ W.hi)
    (fit : w+2 ≤ (W.env 0).width) (bound : widest xs ≤ w) (total : magnitude xs ≤ w)
    (hj : j < xs.length) (h : Acc p xs (j+1) s) :
    Traffic W body s (7*w+27) scanWrites (Acc p xs j) [readAt p xs j] := by
  have room : 256 < W.hi := by omega
  have wz := GridRAM.widest_le.mp bound _ (List.getElem_mem hj)
  have wa : widest (xs.drop (j+1)) ≤ w :=
    GridRAM.widest_le.mpr fun z hz => GridRAM.widest_le.mp bound z (List.mem_of_mem_drop hz)
  have ws := (drop_le xs (j+1)).trans total
  have fetch := GridRAM.fetch_traffic high top hj (wz.trans (by omega)) h.read
  have path := fetch.seq fun _ fv hv =>
    (Traffic.of_direct (GridRAM.measure_run room fit wz hv.2) (fun _ => rfl)).seq fun _ fw hw =>
      Traffic.of_direct ((GridRAM.max_run room (by omega : w+1 ≤ (W.env 0).width)
        ((Setup.size_self _).trans wa) ((Setup.size_self _).trans wz)
        ((fw 24 (by decide)).trans ((fv 24 (by decide)).trans h.read.acc)) hw).seq
          fun _ fu hu =>
            (collect_run room (ws.trans (by omega)) (wz.trans (by omega))
              ((fu 35 (by decide)).trans ((fw 35 (by decide)).trans
                ((fv 35 (by decide)).trans h.sum))) ((fu 21 (by decide)).trans hw)).result
              fun _ ff hf =>
                And.intro ((ff 33 (by decide)).trans ((fu 33 (by decide)).trans
                  ((fw 33 (by decide)).trans hv.1)))
                  (And.intro ((ff 24 (by decide)).trans hu) hf)) (fun _ => rfl)
  apply path.mono (by decide) (by omega)
  rintro v fr ⟨left, acc, sum⟩
  refine ⟨⟨wordsAt_frame h.read.data fr ?_, (fr 211 (by decide)).trans h.read.src,
    (fr 37 (by decide)).trans h.read.one, left, ?_⟩, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have sub : a ∈ scanWrites := (show _ ⊆ scanWrites by decide) ha
    rw [scanWrites, Finset.mem_insert, GridRAM.mem_scan] at sub
    rw [mem_rg] at hb
    omega
  · rwa [GridRAM.widest_step xs hj]
  · rwa [magnitude_step xs hj]

/-- The read log records each canonical pair in descending address order.
The bound w is ghost data used to price the actual halving loops. -/
theorem scan_traffic (A : Basis m n) (high : 257 < p) (top : p+2*(m*n) ≤ W.hi)
    (fit : m+n+w+2 ≤ (W.env 0).width) (hw : (Spec.svpBits A).length ≤ w)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Traffic W scan s (scanTicks m n w) scanWrites
      (fun v => v 24 = (entryBits A : ℤ) ∧ v 35 = (magnitude (fields A) : ℤ))
      (reads p (fields A)) := by
  have top' : p+(fields A).length ≤ W.hi := by rwa [GridRAM.fields_length]
  have bound := (GridRAM.fields_bits A).trans_le ((entry_le A).trans hw)
  have total : magnitude (fields A) ≤ w := by rw [input_length, total_eq] at hw; omega
  have start := initial_run high top' (by omega : m+n ≤ (W.env 0).width)
    args (GridRAM.fields_length A) data
  have path := (Traffic.of_direct start (fun _ => rfl)).seq fun _ _ h =>
    Traffic.countdown (I := Acc p (fields A)) (f := readAt p (fields A))
      (by omega) (by decide) (by omega) (fun _ _ r => r.read.left) (fun _ _ => Acc.control high)
      (fun _ _ hj => body_traffic high top' (by omega : w+2 ≤ (W.env 0).width)
        bound total hj) h
  apply path.mono (by decide) ?_
  · intro v _ h
    simpa only [List.drop_zero, GridRAM.fields_bits] using And.intro h.read.acc h.sum
  · rw [GridRAM.fields_length, scanTicks, show 7*w+27+3 = 7*w+30 by omega]

#print axioms scan
#print axioms scan_traffic

end CVPRelease.MoveCount
