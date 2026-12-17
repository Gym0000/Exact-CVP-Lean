import ExactCVP.ReleaseShearMatrixRAMDiagonal

/-! # Decoding the flat tape and scattering the upper-right block -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

def readOps : Ops :=
  [.add r[33] r[213] r[30], .load r[33] r[33], .sub r[33] r[33] r[22]]

/-- For cursor t, the square offset is t plus (t/m + 1) complete
prefixes. With zero columns this block is never entered. -/
def crossOps : Ops :=
  [.ediv r[31] r[30] r[211], .add r[31] r[31] r[22], .mul r[31] r[31] r[24],
   .add r[31] r[30] r[31], .add r[31] r[214] r[31], .add r[32] r[216] r[30]]

def liftBody : Text := .seq (block readOps) (.seq (block crossOps) (block storeOps))
def liftText : Text := scan r[26] liftBody

def readLog (a : Request) (i : Fin a.area) : Log :=
  [none,some (.read (a.src+i.val) (Pilot.B.tag (a.tape i))),none]

def liftLog (a : Request) (i : Fin a.area) : Log :=
  readLog a i ++ (idle 6 ++ pairLog (a.mat+a.cross i) (a.lift+i.val) (a.digit i))

theorem read_run (l : Layout a W) (i : Fin a.area) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ u, Trace W (block readOps) s u 3 tmp (readLog a i) ∧ u 33 = a.digit i := by
  have room := l.room
  have hi := (Nat.add_lt_add_left i.isLt _).trans_le l.srcEnd
  have lo := l.src
  have free : a.src+i.val ≠ 33 := by omega
  have wi := small (W := W) (i := i.val) (by omega)
  have ws := small (W := W) (i := a.src) (by omega)
  have wp := address_word hi.le
  rw [Nat.cast_add] at wp
  have addr : ((a.src : ℤ)+i.val).toNat = a.src+i.val := by omega
  have wt : bits (s (a.src+i.val)) ≤ (W.env 0).width := by
    rw [h.read]
    have := l.wide
    cases a.tape i
    · exact l.one
    · change 2 ≤ _
      omega
  have w1 : bits (s 22) ≤ (W.env 0).width := h.one ▸ l.one
  have safe : safeBlock W readOps s := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.src, idx, wi, ws, wp, addr, free, wt, w1]
    omega
  have wr : writesIn tmp readOps s := by
    simp [readOps, writesIn, Named.Op.lower, writeAddress, tmp]
  have log : blockLog readOps s = readLog a i := by
    simp [readOps, blockLog, Named.Op.lower, instruction, indirect, eval, Finsupp.update_apply,
      h.src, idx, addr, free, h.read, readLog]
  refine ⟨_,Trace.ofOps _ safe wr log,?_⟩
  simp [readOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.src, idx,
    addr, free, h.read, h.one, Request.digit]

theorem cross_run (l : Layout a W) (i : Fin a.area) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ u, Trace W (block crossOps) s u 6 {31,32} (idle 6) ∧
      u 31 = ((a.mat+a.cross i : ℕ) : ℤ) ∧ u 32 = ((a.lift+i.val : ℕ) : ℤ) := by
  have room := l.room
  have top : a.cross i ≤ W.hi := (a.cross_lt i).le.trans ((Nat.le_add_left ..).trans l.matEnd)
  have row : i.val/a.m < a.rows := i.divNat.isLt
  have inc := row.trans_le l.row_le
  have wi := small (i := i.val) (i.isLt.le.trans ((Nat.le_add_left ..).trans l.liftEnd))
  have wm := small (i := a.m) ((Nat.le_add_left ..).trans l.n_le)
  have wt := small ((Nat.le_add_right ..).trans l.matEnd)
  have wb := small ((Nat.le_add_right ..).trans l.liftEnd)
  have wr := address_word l.row_le
  have wq := address_word (Nat.le_of_succ_le inc)
  have wj := address_word (show i.val/a.m + 1 ≤ W.hi from inc)
  have wz := address_word (i := (i.val/a.m+1)*a.rows) ((Nat.le_add_left ..).trans top)
  have wp := address_word top
  simp only [Request.cross, Request.rows, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    Int.natCast_ediv] at wr wq wj wz wp
  have safe : safeBlock W crossOps s := by
    simp [crossOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.cols, h.rows, h.mat, h.lift, h.one, idx, wi, wm, wt, wb,
      wr, wq, wj, wz, wp]
    have := l.wide
    omega
  have wrt : writesIn {31,32} crossOps s := by
    simp [crossOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_,Trace.ofOps _ safe wrt (by rfl),?_⟩
  simp [crossOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.cols, h.rows,
    h.mat, h.lift, h.one, idx, Request.cross, Int.natCast_ediv]

theorem lift_step (l : Layout a W) (i : Fin a.area) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ z, Trace W liftBody s z 11 (slots (a.mat+a.cross i) (a.lift+i.val)) (liftLog a i) ∧
      z 30 = (i.val : ℤ) ∧ z (a.mat+a.cross i) = a.digit i ∧ z (a.lift+i.val) = a.digit i := by
  obtain ⟨v,x,d⟩ := read_run l i h idx
  have iv := (tmp_keep x.frame).trans idx
  obtain ⟨u,y,left,right⟩ := cross_run l i (h.tmp l x.frame) iv
  have hi := l.high ((lift_legal l).left i)
  have hj := l.high ((lift_legal l).right i)
  have top := (Nat.add_lt_add_left (a.cross_lt i) _).trans_le l.matEnd
  have endq := (Nat.add_lt_add_left i.isLt _).trans_le l.liftEnd
  have wd : bits (a.digit i) ≤ (W.env 0).width := by
    rcases a.digit_bit i with e | e
    · rw [e]; exact Nat.zero_le _
    · rw [e]; exact l.one
  obtain ⟨w,tr,iw,out⟩ := store_run hi hj top endq left right
    ((y.frame 33 (by decide)).trans d) wd
  have sub := tmp_sub.trans (work_slots (a.mat+a.cross i) (a.lift+i.val))
  have addrs : ({31,32} : Finset ℕ) ⊆ tmp := by decide
  exact ⟨w,(x.enlarge sub).seq ((y.enlarge (addrs.trans sub)).seq tr),
    iw.trans ((y.frame 30 (by decide)).trans iv),out⟩

theorem lift_run (l : Layout a W) (h : Ready a s) :
    ∃ u, Trace W liftText s u (scanTicks a.area 11) (writes a) (scanLog (liftLog a)) (a.area+1) ∧
      Ready a u ∧ Effect (liftPlan a) s u 0 :=
  scan_run l h (lift_legal l) r[26] ((Nat.le_add_left ..).trans l.liftEnd) h.area
    (fun _ => rfl) (fun i _ g => lift_step l i g)

end CVPRelease.ShearMatrixRAM

