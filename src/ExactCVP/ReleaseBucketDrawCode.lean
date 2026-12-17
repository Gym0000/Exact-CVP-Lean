import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseTruncateBits
import ExactCVP.ReleaseBucketOrder

/-! # Fixed dense draw code and exact deterministic certificates

The doubling test compares the next power to u + 1. Registers 203 and 204
survive the call to the tagged writer. Register 208 is already the required
exclusive end at that return. The remaining descriptors are direct writes.
-/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM

/-- The five live input words. The proof imposes no other initial memory condition. -/
structure Entry (m : LinftySVP.Algorithm.Memory) (u n Q b p : ℕ) : Prop where
  count : m 100 = (u : ℤ)
  rank : m 101 = (n : ℤ)
  quota : m 102 = (Q : ℤ)
  rows : m 103 = (b : ℤ)
  base : m 104 = (p : ℤ)

def k (u : ℕ) := Nat.log 2 u
def len (u n : ℕ) := k u * n + k u
def ep (u n p : ℕ) := p + k u * n
def xp (u n p : ℕ) := ep u n p + k u
def l (u n p : ℕ) := xp u n p + u*n
def r (u n p : ℕ) := l u n p + u
def h (u n p : ℕ) := r u n p + u
def j (u n p : ℕ) := h u n p + 2^k u + 2^k u + u
def out (u n p : ℕ) := j u n p + 2^k u + 2^k u + u + 1

/-- Final pilot descriptor, with the offset directly after the matrix. -/
def Desc (m : LinftySVP.Algorithm.Memory) (u n Q p : ℕ) : Prop :=
  Pilot.B.desc m u n (k u) Q (ep u n p) p (xp u n p)
    (l u n p) (r u n p) (h u n p) (j u n p) (out u n p)

theorem xp_eq (u n p : ℕ) : xp u n p = p + len u n := Nat.add_assoc ..

/-- Start at exponent zero and power one. The signed difference in
register 23 is positive exactly when twice the current power is at most u. -/
def initOps : Ops :=
  [.const r[203] 0, .const r[204] 1, .const r[20] 1, .add r[21] r[100] r[20],
   .const r[22] 2, .sub r[23] r[21] r[22]]

def doubleOps : Ops :=
  [.add r[203] r[203] r[20], .add r[204] r[204] r[204],
   .add r[22] r[204] r[204], .sub r[23] r[21] r[22]]

def logLoop : Text := .whilePos r[23] (block doubleOps)
def logText : Text := .seq (block initOps) logLoop

def argsOps : Ops :=
  [.const r[200] 0, .add r[200] r[104] r[200],
   .mul r[201] r[203] r[101], .add r[201] r[201] r[203]]

def setup : Text := .seq logText (block argsOps)

/-- Restore n in 201. Subtract k from the writer's end in 208 to obtain
the offset address, and copy the original base to 207. -/
def fields : Ops :=
  [.const r[20] 0, .add r[201] r[101] r[20], .add r[202] r[100] r[20],
   .add r[205] r[102] r[20], .sub r[206] r[208] r[203], .add r[207] r[104] r[20]]

def tables : Ops :=
  [.mul r[209] r[100] r[101], .add r[209] r[208] r[209],
   .add r[210] r[209] r[100], .add r[211] r[210] r[100]]

/-- The histogram, prefix and permutation arrays have combined length
2^k + 2^k + u. Place two such regions followed by the sentinel. -/
def ends : Ops :=
  [.add r[21] r[204] r[204], .add r[21] r[21] r[100],
   .add r[212] r[211] r[21], .add r[213] r[212] r[21],
   .const r[20] 1, .add r[213] r[213] r[20]]

def finish : Text := .seq (block fields) (.seq (block tables) (block ends))

/-- One relocatable returning fragment, independent of all five input words. -/
def code : Text := .seq setup (.seq tapeText finish)

def logWrites : Finset ℕ := {20, 21, 22, 23, 203, 204, 256}
def setupWrites := logWrites ∪ arguments
def fieldWrites : Finset ℕ := {20, 201, 202, 205, 206, 207}
def tableWrites : Finset ℕ := {209, 210, 211}
def endWrites : Finset ℕ := {20, 21, 212, 213}
def finishWrites := fieldWrites ∪ (tableWrites ∪ endWrites)
def writes (u n p : ℕ) := setupWrites ∪ (tapeWrites p (len u n) ∪ finishWrites)

/-- Each successful test costs one jump, four arithmetic instructions
and a two-instruction transfer. The failed test and exit take three steps. -/
def logTicks (u : ℕ) := 6 + (7*k u+3)
def setupTicks (u : ℕ) := logTicks u + 4
def ticks (u n : ℕ) := setupTicks u + (tapeTicks (len u n) + 16)

theorem code_size : (lowered code).size = 50 := rfl
theorem ticks_eq (u n : ℕ) : ticks u n = 7*k u + 8*len u n + 37 := by
  rw [ticks, setupTicks, logTicks, tape_ticks]
  omega

/-- The physical address bound stops at the draw. Later buffers are only
integers in registers. The signed table pointer is never dereferenced. -/
def ceiling (u n Q p : ℕ) := out u n p + 2*u + n + Q + 2
def win (u n Q p : ℕ) (high : 257 < p) : Window :=
  ⟨p, p + len u n, LinftySVP.Algorithm.addressBits (ceiling u n Q p), high⟩

structure Room (w : Window) (u n Q p : ℕ) : Prop where
  high : 257 < p
  top : p + len u n ≤ w.hi
  wide : LinftySVP.Algorithm.addressBits (ceiling u n Q p) ≤ w.width

variable {w : Window} {u n Q b p : ℕ} {m z : LinftySVP.Algorithm.Memory}

theorem Room.reg (a : Room w u n Q p) : 257 < w.hi := by
  have := a.top
  have := a.high
  omega

theorem Room.word (a : Room w u n Q p) {x : ℕ} (hx : x ≤ ceiling u n Q p) :
    LinftySVP.Algorithm.bits (x : ℤ) ≤ (w.env 0).width :=
  data_word (w := w) (z := (x : ℤ)) ((Nat.size_le_size hx).trans a.wide)

theorem Entry.frame {E : Finset ℕ} (e : Entry m u n Q b p) (fr : SameOutside E m z)
    (free : ∀ i, 100 ≤ i → i ≤ 104 → i ∉ E) : Entry z u n Q b p :=
  ⟨(fr _ (free 100 (by decide) (by decide))).trans e.count,
   (fr _ (free 101 (by decide) (by decide))).trans e.rank,
   (fr _ (free 102 (by decide) (by decide))).trans e.quota,
   (fr _ (free 103 (by decide) (by decide))).trans e.rows,
   (fr _ (free 104 (by decide) (by decide))).trans e.base⟩

/-- The exact deterministic version of the library judgement, for composing
with a fixed-duration random segment. -/
def Exact (w : Window) (t : Text) (m : LinftySVP.Algorithm.Memory) (d : ℕ) (E : Finset ℕ)
    (post : LinftySVP.Algorithm.Memory → Prop) : Prop :=
  ∃ v, Steps w t m v d ∧ post v ∧ SameOutside E m v ∧ PrefixIn t m d E

variable {t t' : Text} {d d' : ℕ} {E F : Finset ℕ} {post next : LinftySVP.Algorithm.Memory → Prop}

theorem Exact.runs (a : Exact w t m d E post) : Runs w t m d E post := by
  obtain ⟨v, path, ok, fr, pre⟩ := a
  exact ⟨v, d, path, le_rfl, ok, fr, pre⟩

theorem Exact.block {ops : Ops} (a : Pilot.B.DrawBlock w ops m E post) :
    Exact w (block ops) m ops.length E post :=
  ⟨_, Steps.block ops a.safe, a.result, evalBlock_frame a.writes,
    prefixIn_block ops a.safe a.writes⟩

theorem Exact.seq (a : Exact w t m d E post)
    (g : ∀ v, SameOutside E m v → post v → Exact w t' v d' F next) :
    Exact w (.seq t t') m (d+d') (E ∪ F) next := by
  obtain ⟨v, path, ok, fr, pre⟩ := a
  obtain ⟨z, tail, done, frame, wr⟩ := g v fr ok
  exact ⟨z, path.seq tail, done, fr.union_trans frame, prefixIn_seq path pre wr⟩

theorem Exact.result (a : Exact w t m d E post)
    (g : ∀ v, SameOutside E m v → post v → next v) : Exact w t m d E next := by
  obtain ⟨v, path, ok, fr, pre⟩ := a
  exact ⟨v, path, g v fr ok, fr, pre⟩

#print axioms code
#print axioms ticks_eq
#print axioms Exact.runs

end CVPRelease.BucketDraw
