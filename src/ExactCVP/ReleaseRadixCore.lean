import ExactCVP.Base

/-! Two stable bit scans. The split in register 205 is a count from the start of the
destination. Registers 200, 201, 202 and 203 hold the key base, output base, row count
and place value. Register 204 is used only for a separate input list. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {u : ℕ}

/-- The predicate used in the two passes, in order for `false` and `true`. -/
def select (f : Fin u → ℕ) (p : ℕ) (one : Bool) (i : Fin u) : Bool :=
  (f i / p) % 2 == one.toNat

def bucket (f : Fin u → ℕ) (p : ℕ) (one : Bool) (xs : List (Fin u)) :=
  xs.filter (select f p one)

/-- A stable partition of an ID stream. IDs need not be distinct. -/
def scatter (f : Fin u → ℕ) (p : ℕ) (xs : List (Fin u)) :=
  bucket f p false xs ++ bucket f p true xs

def encode (xs : List (Fin u)) : List ℤ := xs.map fun i => (i.val : ℤ)

theorem scatter_length (f : Fin u → ℕ) (p : ℕ) (xs : List (Fin u)) :
    (scatter f p xs).length = xs.length := by
  simp only [scatter, bucket, List.length_append]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : f x / p % 2 = 0 ∨ f x / p % 2 = 1 := by omega
    rcases h with h | h <;> simp [select, h] at * <;> omega

structure Args (m : Memory) (src dst u p : ℕ) : Prop where
  source : m 200 = (src : ℤ)
  dest : m 201 = (dst : ℤ)
  rows : m 202 = (u : ℤ)
  place : m 203 = (p : ℤ)

/-- Local width bounds apply to the actual data operands, including the divisor.
Neither operand needs to be an address. -/
structure Fits (w : Window) (src dst p : ℕ) (f : Fin u → ℕ) : Prop where
  sourceHigh : 256 < src
  destHigh : 256 < dst
  separate : apart src u dst u
  sourceEnd : src + u ≤ w.hi
  destEnd : dst + u ≤ w.hi
  keys : ∀ i, (f i).size ≤ (w.env 0).width
  divisor : p.size ≤ (w.env 0).width

theorem Fits.room {w : Window} {src dst p : ℕ} {f : Fin u → ℕ} (h : Fits w src dst p f) :
    256 < w.hi := by
  have := h.sourceHigh
  have := h.sourceEnd
  omega

theorem Fits.count {w : Window} {src dst p : ℕ} {f : Fin u → ℕ} (h : Fits w src dst p f) :
    u ≤ w.hi := (Nat.le_add_left ..).trans h.destEnd

/-- Registers changed by the traversal, including the compiler control cell. -/
def motion : Finset ℕ := {20, 21, 23, ctl}
def auxRegs : Finset ℕ := rg 24 6
def localRegs : Finset ℕ := insert 205 (insert ctl (rg 20 10))
def inner (dst u : ℕ) : Finset ℕ := insert ctl (insert 22 (auxRegs ∪ rg dst u))
def passWrites (dst u : ℕ) : Finset ℕ := motion ∪ inner dst u
def writes (dst u : ℕ) : Finset ℕ := insert 205 (passWrites dst u)

theorem mem_writes {a dst u : ℕ} : a ∈ writes dst u ↔
    (20 ≤ a ∧ a < 30) ∨ a = 205 ∨ a = 256 ∨ (dst ≤ a ∧ a < dst + u) := by
  simp only [writes, passWrites, motion, inner, auxRegs, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union, mem_rg, show ctl = 256 from rfl]
  omega

theorem mem_local {a : ℕ} : a ∈ localRegs ↔ (20 ≤ a ∧ a < 30) ∨ a = 205 ∨ a = 256 := by
  simp only [localRegs, Finset.mem_insert, mem_rg, show ctl = 256 from rfl]
  omega

theorem motion_sub : motion ⊆ localRegs := by
  intro a ha
  simp only [motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl] at ha
  exact mem_local.mpr (by omega)

theorem aux_sub : auxRegs ⊆ localRegs := by
  intro a ha
  obtain ⟨_,_⟩ := mem_rg.mp ha
  exact mem_local.mpr (by omega)

theorem local_sub (dst u : ℕ) : localRegs ⊆ writes dst u := by
  intro a ha
  have := mem_local.mp ha
  exact mem_writes.mpr (by tauto)

theorem aux_inner (dst u : ℕ) : auxRegs ⊆ inner dst u := by
  intro a ha
  simp [inner, ha]

theorem slot_inner {dst k : ℕ} (hk : k < u) : insert (dst+k) auxRegs ⊆ inner dst u := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | h
  · simp [inner, hk]
  · exact aux_inner _ _ h

theorem split_out {dst : ℕ} (hd : 256 < dst) : 205 ∉ passWrites dst u := by
  simp [passWrites, motion, inner, auxRegs, show ctl = 256 from rfl, show ¬dst ≤ 205 by omega]

theorem inner_avoids {a dst : ℕ} (hd : 256 < dst) (ha : a = 20 ∨ a = 21 ∨ a = 23) :
    a ∉ inner dst u := by
  simp only [inner, auxRegs, Finset.mem_insert, Finset.mem_union, mem_rg, show ctl = 256 from rfl]
  omega

/-- Runtime traversal. The remaining count is in 21, index in 20 and one in 23. -/
def start : Ops := [.const r[20] 0, .add r[21] r[202] r[20], .const r[23] 1]
def nextOps : Ops := [.add r[20] r[20] r[23], .sub r[21] r[21] r[23]]
def sweep (body : Text) : Text :=
  .seq (block start) (.whilePos r[21] (.seq body (block nextOps)))

def fetchDirect : Text := block [.const r[24] 0, .add r[24] r[20] r[24]]
def fetchIDs : Text := block [.add r[24] r[204] r[20], .load r[24] r[24]]
def putID : Text := block [.add r[28] r[201] r[22], .store r[28] r[24]]

/-- Both passes load the key at the current ID and divide by the dynamic place. -/
def bitOps : Ops :=
  [.add r[25] r[200] r[24], .load r[25] r[25], .ediv r[25] r[25] r[203],
   .const r[26] 2, .emod r[27] r[25] r[26]]

def testBit (one : Bool) : Text :=
  .seq (block bitOps) (if one then .skip else .atom (.sub r[27] r[23] r[27]))

def bump : Ops := [.add r[22] r[22] r[23], .const r[27] 0]

/-- The inner loop executes at most once, clearing its own flag on a match. -/
def visit (fetch put : Text) (one : Bool) : Text :=
  .seq fetch (.seq (testBit one) (.whilePos r[27] (.seq put (block bump))))

def saveSplit : Text := block [.const r[205] 0, .add r[205] r[22] r[205]]

def twoPass (fetch put : Text) : Text :=
  .seq (.atom (.const r[22] 0))
    (.seq (sweep (visit fetch put false))
      (.seq saveSplit (sweep (visit fetch put true))))

def direct : Text := twoPass fetchDirect putID
def indirect : Text := twoPass fetchIDs putID

theorem direct_clean : coinFree (lowered direct) = true := rfl
theorem indirect_clean : coinFree (lowered indirect) = true := rfl

end CVPRelease.Radix
