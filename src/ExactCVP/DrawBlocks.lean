import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/- Registers 20, 21 and 22 hold one, the number of remaining bits and the next
   destination. Register 23 is initialized by a fair bit on every iteration. -/
def drawInitOps : Ops :=
  [.const r[20] 1, .sub r[21] r[208] r[206], .sub r[22] r[208] r[21]]

def drawStoreOps : Ops :=
  [.add r[23] r[23] r[20], .store r[22] r[23],
   .add r[22] r[22] r[20], .sub r[21] r[21] r[20]]

def drawBody : Text := .seq (.atom (.fairBit r[23])) (block drawStoreOps)
def drawLoop : Text := .whilePos r[21] drawBody
def drawCode : Text := .seq (block drawInitOps) drawLoop

def drawLoopTicks (L : ℕ) : ℕ := 8 * L + 3
def drawTicks (L : ℕ) : ℕ := 3 + drawLoopTicks L

theorem drawTicks_eq (L : ℕ) : drawTicks L = 8 * L + 6 := by
  unfold drawTicks drawLoopTicks
  omega

theorem drawTicks_le (L : ℕ) : drawTicks L ≤ 8 * (L+1) := by
  rw [drawTicks_eq]
  omega

theorem drawCode_size : (lowered drawCode).size = 13 := rfl

/-- The memory assumptions at a loop test. All other memory is arbitrary. -/
structure DrawReady (ep L : ℕ) (m : Memory) : Prop where
  one : m 20 = 1
  left : m 21 = (L : ℤ)
  ptr : m 22 = (ep : ℤ)

theorem DrawReady.afterTransfer {ep L : ℕ} {m : Memory} (h : DrawReady ep L m) :
    DrawReady ep L (m.update ctl 1) := by
  have c : ctl = 256 := rfl
  constructor <;> simp [c, Finsupp.update_apply, h.one, h.left, h.ptr]

/-- A deterministic block certificate retains its exact duration for PMF composition. -/
structure DrawBlock (w : Window) (ops : Ops) (m : Memory) (E : Finset ℕ)
    (post : Memory → Prop) : Prop where
  safe : safeBlock w ops m
  writes : writesIn E ops m
  result : post (evalBlock ops m)

theorem DrawBlock.runs {w : Window} {ops : Ops} {m : Memory} {E : Finset ℕ}
    {post : Memory → Prop} (h : DrawBlock w ops m E post) :
    Runs w (block ops) m ops.length E post :=
  Runs.block ops h.safe h.writes h.result

theorem drawInit_ok {w : Window} {m : Memory} {ep L : ℕ}
    (high : 257 < ep) (top : ep+L ≤ w.hi)
    (he : m 206 = (ep : ℤ)) (hx : m 208 = ((ep+L : ℕ) : ℤ)) :
    DrawBlock w drawInitOps m temps (DrawReady ep L) := by
  have h20 : 20 < w.hi := by omega
  have h21 : 21 < w.hi := by omega
  have h22 : 22 < w.hi := by omega
  have h206 : 206 < w.hi := by omega
  have h208 : 208 < w.hi := by omega
  have we : addressBits ep ≤ (w.env 0).width := address_word (w := w) (i := ep) (by omega)
  have wl : addressBits L ≤ (w.env 0).width := address_word (w := w) (i := L) (by omega)
  have wx : bits ((ep : ℤ) + L) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add] using address_word top
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  constructor
  · simp [drawInitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, he, hx, h20, h21, h22, h206, h208,
      we, wl, wx, w1]
  · simp [drawInitOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [drawInitOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, hx, he]

/-- The store only reads the pointer and the newly tagged bit. No hypothesis
    on the old destination or the incoming contents of register 23 is needed. -/
theorem drawStore_ok {w : Window} {m : Memory} {ep L : ℕ}
    (high : 257 < ep) (top : ep + (L+1) ≤ w.hi)
    (h : DrawReady ep (L+1) m) (b : Bool) :
    DrawBlock w drawStoreOps (m.update 23 (if b then 1 else 0)) (temps ∪ rg ep 1)
      (fun u => u ep = tag b ∧ DrawReady (ep+1) L u) := by
  have h20 : 20 < w.hi := by omega
  have h21 : 21 < w.hi := by omega
  have h22 : 22 < w.hi := by omega
  have h23 : 23 < w.hi := by omega
  have hp : ep < w.hi := by omega
  have ne20 : 20 ≠ ep := by omega
  have ne21 : 21 ≠ ep := by omega
  have ne22 : 22 ≠ ep := by omega
  have wp : addressBits ep ≤ (w.env 0).width := address_word hp.le
  have wl : bits ((L : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using address_word (w := w) (i := L+1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  constructor
  · cases b <;> simp [drawStoreOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      Op.eval, memoryAddresses, operands, Finsupp.update_apply, h.ptr, h.left, h.one,
      h20, h21, h22, h23, hp, ne20, ne21, ne22, wp, wl, w0, w1, w2]
  · simp [drawStoreOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, h.ptr]
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals cases b <;> simp [drawStoreOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, h.ptr, h.left, h.one, ne20, ne21, ne22, Ne.symm ne21,
      Ne.symm ne22, tag]

end Pilot.B
