import ExactCVP.ReleaseShearMatrixRAMFormula

/-! # Writing identical diagonal words to two arrays -/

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

def flagOps : Ops :=
  [.sub r[34] r[30] r[24], .ediv r[34] r[34] r[25],
   .sub r[35] r[30] r[29], .ediv r[35] r[35] r[25]]

def scaleOps : Ops :=
  [.sub r[33] r[21] r[22], .mul r[33] r[34] r[33], .sub r[33] r[22] r[33],
   .mul r[35] r[35] r[21], .sub r[33] r[33] r[35]]

def diagAddr : Ops :=
  [.mul r[31] r[30] r[25], .add r[31] r[31] r[30], .add r[31] r[214] r[31],
   .add r[32] r[215] r[30]]

def diagBody : Text := .seq (block flagOps) (.seq (block scaleOps)
  (.seq (block diagAddr) (block storeOps)))

def diagText : Text := scan r[25] diagBody

def diagLog (a : Request) (i : Fin a.n) : Log :=
  idle 4 ++ (idle 5 ++ (idle 4 ++ pairLog (a.mat+pos i i) (a.diag+i.val) (a.D i)))

theorem Ready.tmp (h : Ready a s) (l : Layout a W)
    (fr : SameOutside tmp s u) : Ready a u :=
  h.frame l (fr.mono (tmp_sub.trans Finset.subset_union_left))

theorem flag_run (l : Layout a W) (i : Fin a.n) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ u, Trace W (block flagOps) s u 4 tmp (idle 4) ∧
      u 34 = flag i a.rows ∧ u 35 = flag i a.cut := by
  have room := l.room
  have top := i.isLt.le.trans l.n_le
  have wr := l.row_le
  have wc := a.cut_le.trans wr
  have safe : safeBlock W flagOps s := by
    have w1 : bits (s 30) ≤ (W.env 0).width := idx ▸ address_word top
    have w2 : bits (s 24) ≤ (W.env 0).width := h.rows ▸ address_word wr
    have w3 : bits (s 25) ≤ (W.env 0).width := h.dimN ▸ address_word l.n_le
    have w4 : bits (s 29) ≤ (W.env 0).width := h.cut ▸ address_word wc
    have w5 : bits (s 30 - s 24) ≤ (W.env 0).width := by rw [idx,h.rows]; exact Loop.address_diff top wr
    have w6 : bits (s 30 - s 29) ≤ (W.env 0).width := by rw [idx,h.cut]; exact Loop.address_diff top wc
    simp [flagOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, w1,w2,w3,w4,w5,w6]
    omega
  have wrt : writesIn tmp flagOps s := by
    simp [flagOps, writesIn, Named.Op.lower, writeAddress, tmp]
  refine ⟨_,Trace.ofOps _ safe wrt (by rfl),?_⟩
  simp [flagOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx,
    h.rows, h.cut, h.dimN, flag]

theorem scale_run (l : Layout a W) (i : Fin a.n) (h : Ready a s)
    (row : s 34 = flag i a.rows) (cut : s 35 = flag i a.cut) :
    ∃ u, Trace W (block scaleOps) s u 5 tmp (idle 5) ∧ u 33 = a.D i := by
  have room := l.room
  have wide := l.wide
  have hr : a.rows ≤ a.n := Nat.le_add_right ..
  have r : bits (s 34) ≤ 1 := row ▸ flag_bits i hr
  have c : bits (s 35) ≤ 1 := cut ▸ flag_bits i (a.cut_le.trans hr)
  have wp : bits (s 21) ≤ a.J+1 := h.power ▸ a.power_bits
  have one : bits (s 22) ≤ 1 := by rw [h.one]; decide
  have ws := LinftySVP.Algorithm.bits_sub_bound _ _ wp (one.trans (by omega))
  have wp1 : bits (s 34 * (s 21 - s 22)) ≤ a.J+3 :=
    (LinftySVP.Algorithm.bits_mul_bound ..).trans (by omega)
  have wp2 : bits (s 35 * s 21) ≤ a.J+2 := (LinftySVP.Algorithm.bits_mul_bound ..).trans (by omega)
  have wf := LinftySVP.Algorithm.bits_sub_bound _ _ (one.trans (show 1 ≤ a.J+3 by omega)) wp1
  have safe : safeBlock W scaleOps s := by
    simp [scaleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply]
    omega
  have wr : writesIn tmp scaleOps s := by
    simp [scaleOps, writesIn, Named.Op.lower, writeAddress, tmp]
  refine ⟨_,Trace.ofOps _ safe wr (by rfl),?_⟩
  simp [scaleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.power, h.one,
    row, cut, diag_eq]

theorem diag_addr_run (l : Layout a W) (i : Fin a.n) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ u, Trace W (block diagAddr) s u 4 {31,32} (idle 4) ∧
      u 31 = ((a.mat+pos i i : ℕ) : ℤ) ∧ u 32 = ((a.diag+i.val : ℕ) : ℤ) := by
  have room := l.room
  have bound : i.val*a.n + i.val ≤ W.hi :=
    (Edge.flat_bound i i).le.trans ((Nat.le_add_left ..).trans l.matEnd)
  have wp := address_word bound
  have wo := address_word (w := W) (i := i.val*a.n) (by omega)
  rw [Nat.cast_add,Nat.cast_mul] at wp
  rw [Nat.cast_mul] at wo
  have wi := small (i.isLt.le.trans l.n_le)
  have wt := small ((Nat.le_add_right ..).trans l.matEnd)
  have wd := small ((Nat.le_add_right ..).trans l.diagEnd)
  have wn := address_word l.n_le
  simp only [Request.n,Request.rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at wn wo wp
  have safe : safeBlock W diagAddr s := by
    simp [diagAddr, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.mat, h.diag, h.dimN, idx, wi, wt, wd, wn, wo, wp]
    omega
  have wr : writesIn {31,32} diagAddr s := by
    simp [diagAddr, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_,Trace.ofOps _ safe wr (by rfl),?_⟩
  simp [diagAddr, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx,
    h.mat, h.diag, h.dimN, pos]

theorem diag_step (l : Layout a W) (i : Fin a.n) (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ z, Trace W diagBody s z 15 (slots (a.mat+pos i i) (a.diag+i.val)) (diagLog a i) ∧
      z 30 = (i.val : ℤ) ∧ z (a.mat+pos i i) = a.D i ∧ z (a.diag+i.val) = a.D i := by
  obtain ⟨v,x,r,c⟩ := flag_run l i h idx
  have hv := h.tmp l x.frame
  obtain ⟨t,y,p⟩ := scale_run l i hv r c
  have it := (tmp_keep y.frame).trans ((tmp_keep x.frame).trans idx)
  obtain ⟨u,z,left,right⟩ := diag_addr_run l i (hv.tmp l y.frame) it
  have hi := l.high ((diag_legal l).left i)
  have hj := l.high ((diag_legal l).right i)
  have top : a.mat+pos i i < W.hi :=
    (Nat.add_lt_add_left (Edge.flat_bound i i) _).trans_le l.matEnd
  have endq := (Nat.add_lt_add_left i.isLt _).trans_le l.diagEnd
  obtain ⟨w,tr,iw,out⟩ := store_run hi hj top endq left right
    ((z.frame 33 (by decide)).trans p) (diag_bits l i)
  have sub := tmp_sub.trans (work_slots (a.mat+pos i i) (a.diag+i.val))
  have addrs : ({31,32} : Finset ℕ) ⊆ tmp := by decide
  exact ⟨w,(x.enlarge sub).seq ((y.enlarge sub).seq
    ((z.enlarge (addrs.trans sub)).seq tr)),iw.trans ((z.frame 30 (by decide)).trans it),out⟩

theorem diag_run (l : Layout a W) (h : Ready a s) :
    ∃ u, Trace W diagText s u (scanTicks a.n 15) (writes a) (scanLog (diagLog a)) (a.n+1) ∧
      Ready a u ∧ Effect (diagPlan a) s u 0 :=
  scan_run l h (diag_legal l) r[25] l.n_le h.dimN
    (fun _ => rfl) (fun i _ g => diag_step l i g)

end CVPRelease.ShearMatrixRAM

