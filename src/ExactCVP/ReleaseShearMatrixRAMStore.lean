import ExactCVP.ReleaseShearMatrixRAMScan

/-! # Single clearing store and paired output stores -/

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

def clearOps : Ops :=
  [.add r[31] r[214] r[30], .const r[33] 0, .store r[31] r[33]]

def clearPlan (a : Request) : Plan a.cells :=
  ⟨fun i => a.mat+i.val, fun i => a.mat+i.val, fun _ => 0⟩

def clearLog (a : Request) (i : Fin a.cells) : Log :=
  [none,none,some (.write (a.mat+i.val) 0)]

theorem in_square {k : ℕ} (hi : k < a.cells) : a.mat+k ∈ buffers a := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [mem_rg]
  omega

theorem clear_legal (a : Request) : Legal a (clearPlan a) := by
  refine ⟨fun i => in_square i.isLt,fun i => in_square i.isLt,?_⟩
  intro i j ne
  simp [clearPlan, show i.val ≠ j.val from fun he => ne (Fin.ext he)]

theorem clear_step (l : Layout a W) (i : Fin a.cells)
    (h : Ready a s) (idx : s 30 = (i.val : ℤ)) :
    ∃ z, Trace W (block clearOps) s z 3 (slots (a.mat+i.val) (a.mat+i.val)) (clearLog a i) ∧
      z 30 = (i.val : ℤ) ∧ z (a.mat+i.val) = 0 ∧ z (a.mat+i.val) = 0 := by
  have room := l.room
  have bot := l.mat
  have top := l.matEnd
  have hi : a.mat+i.val < W.hi := by omega
  have wi := small (W := W) (i := i.val) (by omega)
  have wm := small (W := W) (i := a.mat) (by omega)
  have wp := address_word hi.le
  rw [Nat.cast_add] at wp
  have addr : ((a.mat : ℤ)+i.val).toNat = a.mat+i.val := by omega
  have safe : safeBlock W clearOps s := by
    simp [clearOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.mat, idx, wi, wm, wp, addr]
    omega
  have wr : writesIn (slots (a.mat+i.val) (a.mat+i.val)) clearOps s := by
    simp [clearOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      h.mat, idx, addr, mem_slots, mem_work]
  have log : blockLog clearOps s = clearLog a i := by
    simp [clearOps, blockLog, Named.Op.lower, instruction, indirect, eval, Finsupp.update_apply,
      h.mat, idx, addr, clearLog]
  refine ⟨_,Trace.ofOps _ safe wr log,?_⟩
  simp [clearOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.mat, idx,
    addr, show 30 ≠ a.mat+i.val by omega]

def clearText : Text := scan r[27] (block clearOps)

theorem clear_run (l : Layout a W) (h : Ready a s) :
    ∃ u, Trace W clearText s u (scanTicks a.cells 3) (writes a) (scanLog (clearLog a)) (a.cells+1) ∧
      Ready a u ∧ Effect (clearPlan a) s u 0 :=
  scan_run l h (clear_legal a) r[27] ((Nat.le_add_left ..).trans l.matEnd) h.cells
    (fun _ => rfl) (fun i _ g => clear_step l i g)

def storeOps : Ops := [.store r[31] r[33], .store r[32] r[33]]
def pairLog (p q : ℕ) (x : ℤ) : Log := [some (.write p x), some (.write q x)]

/-- At this point both effective addresses and the common value have
already been calculated. No initial values of the targets are read. -/
theorem store_run {p q : ℕ} {x : ℤ}
    (hp : 256 < p) (hq : 256 < q) (top : p < W.hi) (endq : q < W.hi)
    (left : s 31 = (p : ℤ)) (right : s 32 = (q : ℤ)) (word : s 33 = x)
    (wide : bits x ≤ (W.env 0).width) :
    ∃ z, Trace W (block storeOps) s z 2 (slots p q) (pairLog p q x) ∧
      z 30 = s 30 ∧ z p = x ∧ z q = x := by
  have wp := small top.le
  have wq := small endq.le
  have free : 32 ≠ p := by omega
  have val : 33 ≠ p := by omega
  have safe : safeBlock W storeOps s := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, left, right, word, wp, wq, wide, free, val]
    omega
  have wr : writesIn (slots p q) storeOps s := by
    simp [storeOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      left, right, mem_slots, free]
  have log : blockLog storeOps s = pairLog p q x := by
    simp [storeOps, blockLog, Named.Op.lower, instruction, indirect, eval, Finsupp.update_apply,
      left, right, word, free, val, pairLog]
  refine ⟨_,Trace.ofOps _ safe wr log,?_⟩
  simp [storeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, left, right, word,
    free, val, show 30 ≠ p by omega, show 30 ≠ q by omega]

def tmp := rg 31 9

theorem tmp_sub : tmp ⊆ work := by
  intro i
  rw [tmp,mem_rg,mem_work]
  omega

theorem tmp_keep (fr : SameOutside tmp s u) : u 30 = s 30 := fr _ (by decide)

end CVPRelease.ShearMatrixRAM

