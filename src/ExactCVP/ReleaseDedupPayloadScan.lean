import ExactCVP.ReleaseDedupPayloadMaximum

/-! # Linear scan of the actual signed cells, with exact transfer counts -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp,
  writeAddress → opWrite
open Edge (ExactRun RowAt)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
variable {p d j : ℕ} {x : Fin d → ℤ}

def startOps : Ops :=
  [.const r[23] 1, .const r[20] 0, .mul r[24] r[211] r[212], .mul r[25] r[210] r[23]]
def readOps : Ops :=
  [.load r[26] r[25], .add r[25] r[25] r[23], .sub r[24] r[24] r[23]]
def scanBody : Text := .seq (block readOps) magnitudeText
def scan : Text := .seq (block startOps) (.whilePos r[24] scanBody)
def scanWrites : Finset ℕ := {20, 23, 24, 25, 26, 27, 256}
def scanTicks (d : ℕ) := 4 + (d*(13+3)+3)

/-- The pointer addresses the first unprocessed word. The accumulator
is exactly the maximum magnitude in the preceding prefix. -/
structure Scanning (p : ℕ) (x : Fin d → ℤ) (j : ℕ) (s : Mem) : Prop where
  data : RowAt s p x
  one : s 23 = 1
  left : s 24 = (j : ℤ)
  ptr : s 25 = ((p+(d-j) : ℕ) : ℤ)
  acc : s 20 = (peak x (d-j) : ℤ)

theorem scan_frame (fr : SameOutside scanWrites s z) (high : 256 < p)
    (data : RowAt s p x) : RowAt z p x := by
  intro i
  exact (fr _ (by simp only [scanWrites, Finset.mem_insert, Finset.mem_singleton]
                  omega)).trans (data i)

theorem Scanning.control (h : Scanning p x j s) (high : 256 < p) :
    Scanning p x j (s.update ctl 1) := by
  have fr := (SameOutside.refl scanWrites s).update (by decide : ctl ∈ scanWrites) 1
  refine ⟨scan_frame fr high h.data, ?_, ?_, ?_, ?_⟩ <;>
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.one, h.left, h.ptr, h.acc]

theorem start_exact {x : Fin (r*m) → ℤ} (area : StableLast.Area W p (r*m))
    (hr : r ≤ W.hi) (wm : m.size ≤ (W.env 0).width)
    (source : s 210 = (p : ℤ)) (rows : s 211 = (r : ℤ)) (dim : s 212 = (m : ℤ))
    (data : RowAt s p x) :
    ∃ v, ExactRun W (block startOps) s v 4 scanWrites ∧ Scanning p x (r*m) v := by
  have room := area.room
  have wp : addrBits p ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans area.bound)
  have wr : addrBits r ≤ (W.env 0).width := address_word hr
  have wd : addrBits m ≤ (W.env 0).width := wm
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bitCount (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, source, rows, dim, wp, wr, wd, one, zero]
    omega
  have wrs : writesIn scanWrites startOps s := by
    simp [startOps, scanWrites, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock startOps safe wrs
  refine ⟨_, path, scan_frame path.frame area.high data, ?_, ?_, ?_, ?_⟩ <;>
    simp [startOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      source, rows, dim, peak]

theorem read_exact {a : ℕ} {y : ℤ} (lo : 256 < a) (hi : a < W.hi) (hj : j < W.hi)
    (ptr : s 25 = (a : ℤ)) (one : s 23 = 1) (left : s 24 = ((j+1 : ℕ) : ℤ))
    (cell : s a = y) (wide : bitCount y ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block readOps) s v 3 {24, 25, 26} ∧
      v 25 = ((a+1 : ℕ) : ℤ) ∧ v 24 = (j : ℤ) ∧ v 26 = y := by
  have wa : addrBits a ≤ (W.env 0).width := address_word hi.le
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : bitCount ((j : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hj
  have safe : safeBlock W readOps s := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, ptr, one, left, cell, wide, wa, wo, wc]
    omega
  have wr : writesIn {24, 25, 26} readOps s := by
    simp [readOps, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, ExactRun.ofBlock readOps safe wr, ?_, ?_, ?_⟩ <;>
    simp [readOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, one, left, cell]

theorem Scanning.step (h : Scanning p x (j+1) s) (area : StableLast.Area W p d)
    (fit : Edge.Fits w x) (space : w+1 ≤ (W.env 0).width) (hj : j < d) :
    ∃ z, ExactRun W scanBody s z 13 scanWrites ∧ Scanning p x j z := by
  let i : Fin d := ⟨d-(j+1), by omega⟩
  have next : d-j = i.val+1 := by dsimp [i]; omega
  have hi := area.bound
  have lo := area.high
  obtain ⟨v, read, ptr, left, val⟩ := read_exact (W := W) (j := j) (a := p+i.val) (by omega) (by omega)
    (by omega) h.ptr h.one h.left (h.data i) ((fit i).trans (by omega))
  have wa : (peak x i.val).size ≤ w :=
    (peak_fits ..).mpr (fun a _ => fit a)
  obtain ⟨z, step, acc⟩ := magnitude_exact area.room space wa (fit i)
    ((read.frame _ (by decide)).trans h.acc) val
  have path := (read.enlarge (by decide : ({24, 25, 26} : Finset ℕ) ⊆ scanWrites)).seq
    (step.enlarge (by decide : magnitudeWrites ⊆ scanWrites))
  refine ⟨z, path, scan_frame path.frame lo h.data, ?_,
    (step.frame _ (by decide)).trans left, ?_, ?_⟩
  · exact (step.frame _ (by decide)).trans ((read.frame _ (by decide)).trans h.one)
  · rw [next, ← Nat.add_assoc]
    exact (step.frame _ (by decide)).trans ptr
  · rw [next, peak_step]
    exact acc

/-- Exactly sixteen ticks per word, including both comparisons and loop
control. The empty scan still initializes the accumulator and exits. -/
theorem scan_exact (area : StableLast.Area W p (r*m)) (hr : r ≤ W.hi)
    (wm : m.size ≤ (W.env 0).width) (space : w+1 ≤ (W.env 0).width)
    (source : s 210 = (p : ℤ)) (rows : s 211 = (r : ℤ)) (dim : s 212 = (m : ℤ))
    (data : TableAt s p X) (fit : FitsTable w X) :
    ∃ z, ExactRun W scan s z (scanTicks (r*m)) scanWrites ∧
      z 20 = (peak (flat X) (r*m) : ℤ) ∧ z 23 = 1 := by
  obtain ⟨v, start, init⟩ := start_exact (x := flat X) area hr wm source rows dim
    (Edge.tableAt_iff_flat.mp data)
  have small : Edge.Fits w (flat X) := fun i => fit i.divNat i.modNat
  obtain ⟨z, path, done, _⟩ := ExactRun.countdown (r := 24) (b := scanBody)
    (I := Scanning p (flat X)) (ticks := 13) area.room (by decide) area.count
    (fun _ _ h => h.left) (fun _ _ h => h.control area.high)
    (fun _ _ hj h => h.step area small space hj) init
  exact ⟨z, start.seq path, done.acc, done.one⟩

#print axioms startOps
#print axioms readOps
#print axioms scanBody
#print axioms scan_frame
#print axioms Scanning.control
#print axioms start_exact
#print axioms read_exact
#print axioms scan
#print axioms scanTicks
#print axioms Scanning.step
#print axioms scan_exact

end CVPRelease.DedupPayload
