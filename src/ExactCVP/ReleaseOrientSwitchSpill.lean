import ExactCVP.ReleaseOrientSwitchOrders

/-!
# A linked slot which violates the old prefix and endpoint frames

This example has an absolute jump over a halt while 129 and 265 are
borrowed. It restores both, leaves 139, 257 and 264 overwritten, and
uses the existing seven-instruction descriptor writer. It will be used
when both dense orders must time out.
-/

namespace CVPRelease.OrientSwitch.Spill

open LinftySVP.Algorithm (Memory Program State run bits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op transfer transfer_pc)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open OrientFork (Request Paid Raw pay)
open OrientFork.Timeout (slot)
open Edge (ExactRun)

def saveOps : Ops :=
  [.const r[19] 0, .add r[139] r[129] r[19], .const r[129] (-1),
   .const r[20] 257, .store r[20] r[129], .const r[20] 264, .store r[20] r[129],
   .const r[20] 265, .load r[21] r[20], .store r[20] r[129]]

def restoreOps : Ops := [.store r[20] r[21], .add r[129] r[139] r[19]]

def linked (pc : ℕ) : Program :=
  textSlot (block saveOps) pc ++
    ([.const ctl 1, .jmpPos ctl (pc+13)] ++
      ([.halt] ++ (textSlot (block restoreOps) (pc+13) ++ textSlot slot (pc+15))))

theorem length (pc : ℕ) : (linked pc).length = 22 := rfl

def area (F w : ℕ) : Window := ⟨258, F+4, w+10, by decide⟩
def cells : Finset ℕ := {19,20,21,129,139,256,257,264,265}

structure Borrowed (u v : Memory) : Prop where
  zero : v 19 = 0
  addr : v 20 = 265
  saved : v 21 = u 265
  free : v 139 = u 129
  lost : v 129 = -1
  first : v 257 = -1
  last : v 264 = -1
  high : v 265 = -1

structure Restored (F : ℕ) (u v : Memory) : Prop where
  kept : Frame F u v
  above : ∀ i ≥ 265, v i = u i
  free : v 139 = u 129
  first : v 257 = -1
  last : v 264 = -1

variable {F w m n : ℕ} {r : Request m n} {u v : Memory}
    {P : Program} {s z : State}

theorem save_exact (hi : 265 ≤ F) (free : u 129 = (F : ℤ)) (bound : bits (u 265) ≤ w) :
    ExactRun (area F w) (block saveOps) u (evalBlock saveOps u) 10 cells ∧
    Borrowed u (evalBlock saveOps u) := by
  have fit : bits (u 265) ≤ ((area F w).env 0).width :=
    data_word (bound.trans (Nat.le_add_right ..))
  have addr : bits (u 129) ≤ ((area F w).env 0).width := by
    rw [free]; exact address_word (Nat.le_add_right ..)
  have a : bits 257 ≤ ((area F w).env 0).width := address_word (i := 257)
    (by change 257 ≤ F+4; omega)
  have b : bits 264 ≤ ((area F w).env 0).width := address_word (i := 264)
    (by change 264 ≤ F+4; omega)
  have c : bits 265 ≤ ((area F w).env 0).width := address_word (i := 265)
    (by change 265 ≤ F+4; omega)
  have d : 1 ≤ ((area F w).env 0).width :=
    by simp [Window.env]
  have safe : safeBlock (area F w) saveOps u := by
    simp [saveOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, addr, a, b, c, d, fit]
    simp only [area]
    omega
  have wr : writesIn cells saveOps u := by
    simp [saveOps, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, cells]
  refine ⟨ExactRun.ofBlock saveOps safe wr, ?_⟩
  constructor <;> simp [saveOps, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem restore_exact (hi : 265 ≤ F) (free : u 129 = (F : ℤ)) (bound : bits (u 265) ≤ w)
    (b : Borrowed u v) (fr : SameOutside cells u v) :
    ExactRun (area F w) (block restoreOps) v (evalBlock restoreOps v) 2 cells ∧
    Restored F u (evalBlock restoreOps v) := by
  have fit : bits (v 21) ≤ ((area F w).env 0).width := by
    rw [b.saved]; exact data_word (bound.trans (Nat.le_add_right ..))
  have addr : bits (v 139) ≤ ((area F w).env 0).width := by
    rw [b.free, free]; exact address_word (Nat.le_add_right ..)
  have c : bits 265 ≤ ((area F w).env 0).width := address_word (i := 265)
    (by change 265 ≤ F+4; omega)
  have safe : safeBlock (area F w) restoreOps v := by
    simp [restoreOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, b.addr, b.zero, fit, addr, c]
    simp only [area]
    omega
  have wr : writesIn cells restoreOps v := by
    simp [restoreOps, writesIn, lower, Op.writeAddress, cells, b.addr]
  have path := ExactRun.ofBlock restoreOps safe wr
  have ok (i : ℕ) (lo : 120 ≤ i ∧ i ≤ 131 ∨ 265 ≤ i) : evalBlock restoreOps v i = u i := by
    by_cases a : i = 129
    · subst i
      simp [restoreOps, evalBlock, lower, Op.eval, Finsupp.update_apply, b.addr, b.zero, b.free]
    by_cases t : i = 265
    · subst i
      simp [restoreOps, evalBlock, lower, Op.eval, Finsupp.update_apply, b.addr, b.saved]
    exact (fr.trans path.frame) i (by simp only [cells, Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨path, ⟨fun i l h => ok i (.inl ⟨l,h⟩), fun i l _ => ok i (.inr l)⟩,
    fun i l => ok i (.inr l), ?_, ?_, ?_⟩ <;>
    simp [restoreOps, evalBlock, lower, Op.eval, Finsupp.update_apply, b.addr,
      b.free, b.first, b.last]

theorem Borrowed.control {x : Memory} (b : Borrowed u v) (fr : SameOutside {256} v x) :
    Borrowed u x := by
  constructor <;> rw [fr _ (by decide)]
  exacts [b.zero, b.addr, b.saved, b.free, b.lost, b.first, b.last, b.high]

theorem borrowed_run (d : DenseEntry r linked P s z) (bound : bits (z.mem 265) ≤ w) :
    let W := area r.F w
    let L := foldPC linked s.pc
    ∃ x y, Paid W L P z x 10 cells ∧ Borrowed z.mem x.mem ∧
      Paid W L P z y 14 cells ∧ Restored r.F z.mem y.mem ∧
      At P y.pc (textSlot slot y.pc) ∧ y.pc+7 = L := by
  intro W L
  have hi := d.high.free d.raw
  have put : At P z.pc (linked z.pc) := d.placed
  unfold linked at put
  have eq : z.pc+22 = L := by rw [← length]; exact d.next
  obtain ⟨first, borrowed⟩ := save_exact hi d.raw.regs.free bound
  obtain ⟨x, a, px, b⟩ := pay (post := Borrowed z.mem) first borrowed d.live put.left
    (show z.pc+10 ≤ L by omega)
  change x.pc = z.pc+10 at px
  have edge : At P x.pc [.const ctl 1, .jmpPos ctl (z.pc+13)] := by
    rw [px]; exact put.right.left
  have span := Steps.transferSpan (w := W) a.live edge (show z.pc+13 ≤ L by omega)
    (by change 256 < r.F+4; omega)
  let t := transfer ctl (z.pc+13) x
  have jump : Paid W L P x t 2 {256} :=
    ⟨span, rfl, Build.Trace.edge a.live edge (by decide)⟩
  have move : Paid W L P x t 2 cells :=
    ⟨span, rfl, writePrefix_mono jump.written (by simp [cells])⟩
  have start := a.join move
  have tp : t.pc = z.pc+13 := transfer_pc ..
  have here : At P t.pc (textSlot (block restoreOps) t.pc) := by
    rw [tp]; exact put.right.right.right.left
  obtain ⟨last, restored⟩ := restore_exact hi d.raw.regs.free bound
    (b.control jump.frame) start.frame
  obtain ⟨y, c, py, res⟩ := pay (post := Restored r.F z.mem) last restored jump.live here
    (show t.pc+2 ≤ L by omega)
  change y.pc = t.pc+2 at py
  have addr : y.pc = z.pc+15 := by omega
  exact ⟨x, y, a, b, start.join c, res, by rw [addr]; exact put.right.right.right.right,
    by omega⟩

#print axioms saveOps
#print axioms restoreOps
#print axioms linked
#print axioms length
#print axioms save_exact
#print axioms restore_exact
#print axioms Borrowed.control
#print axioms borrowed_run

end CVPRelease.OrientSwitch.Spill
