import ExactCVP.ReleaseDualDedup
import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseGroupBuild

/-!
# Wiring two resident projections to the rectangular search

Register 133 is the temporary zero and the last destination. The first
addition consumes the live difference count in 22. No value in the old
destination bank or in any scratch register is required.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)

/-- The persistent input words owned by the caller. -/
structure Caller (x o sh z n v m : ℕ) (s : Memory) : Prop where
  dim : s 165 = (m : ℤ)
  rank : s 174 = (n : ℤ)
  coeff : s 175 = (x : ℤ)
  other : s 176 = (o : ℤ)
  shift : s 177 = (sh : ℤ)
  count : s 178 = (v : ℤ)
  scored : s 179 = (z : ℤ)

/-- The seven words still needed from the two independent passes. -/
structure Dual (p : Bank) (a b : ℕ) (s : Memory) : Prop where
  lenX : s 235 = (a : ℤ)
  x : s 236 = (p.x : ℤ)
  mid : s 237 = (p.mid : ℤ)
  lenY : s 22 = (b : ℤ)
  y : s 217 = (p.y : ℤ)
  diff : s 221 = (p.diff : ℤ)
  free : s 234 = (p.free : ℤ)

structure Args (p : Bank) (n a b v m : ℕ) (s : Memory) : Prop where
  caller : Caller p.coeff p.other p.shift p.z n v m s
  dual : Dual p a b s

/-- Input to the adapter in terms of just the live words and arrays.
The mapping back to the original occurrences is established separately. -/
structure Live (p : Bank) (C : Twice.Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Spec.Coeff n) (s : Memory) : Prop where
  space : Space p n a b v m q
  args : Args p n a b v m s
  represents : RecoverRows.Represents D R
  data : Payload p C D R h s
  clean : Guest.Clean p.free s

def countOps : Ops :=
  [.const r[133] 0, .add r[128] r[22] r[133], .add r[127] r[235] r[133],
   .add r[129] r[178] r[133], .add r[130] r[165] r[133],
   .add r[131] r[236] r[133], .add r[132] r[217] r[133], .add r[126] r[234] r[133]]

def baseOps : Ops :=
  [.add r[120] r[174] r[133], .add r[121] r[175] r[133],
   .add r[122] r[237] r[133], .add r[123] r[221] r[133],
   .add r[124] r[176] r[133], .add r[125] r[177] r[133], .add r[133] r[179] r[133]]

def text : Text := .seq (block countOps) (block baseOps)
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc
def writes := rg 120 14
def ticks : ℕ := 15

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 15 := rfl
theorem length (pc : ℕ) : (code pc).length = 15 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem mem_writes {i : ℕ} : i ∈ writes ↔ 120 ≤ i ∧ i < 134 := mem_rg

/-- Even a zero stride does not remove a count from the operand bound. -/
def top (p : Bank) (n a b v m : ℕ) := max p.free (max n (max a (max b (max v m))))
def window (p : Bank) (n a b v m : ℕ) : Window := ⟨258, top p n a b v m, 0, by decide⟩

def addrWidth (p : Bank) (n a b v m pc : ℕ) :=
  GroupSlice.magnitudeBits (max (top p n a b v m) (pc+15))

def fee (p : Bank) (n a b v m pc : ℕ) :=
  let A := addrWidth p n a b v m pc
  (1 + 3*A + Nat.pow (A+3) 2) * ticks

def budget (p : Bank) (n a b v m pc : ℕ) : Adaptive.Charge :=
  ⟨ticks, fee p n a b v m pc⟩

theorem addrWidth_eq (p : Bank) (n a b v m pc : ℕ) :
    addrWidth p n a b v m pc = addressBits (max (top p n a b v m) (pc+15)) :=
  GroupSlice.magnitudeBits_eq _

theorem width_eq (p : Bank) (n a b v m pc : ℕ) :
    ((window p n a b v m).env (pc+15)).width = addrWidth p n a b v m pc + 2 := by
  rw [addrWidth_eq]
  simp only [window, Window.env, zero_add]

theorem fee_eq (p : Bank) (n a b v m pc : ℕ) :
    (window p n a b v m).unit (pc+15) * ticks = fee p n a b v m pc := by
  rw [Window.unit, width_eq, fee, addrWidth_eq]
  rfl

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}

theorem Caller.keep {x o sh w : ℕ} (e : Caller x o sh w n v m s)
    (same : ∀ i, 134 ≤ i → i < 200 → u i = s i) : Caller x o sh w n v m u := by
  cases e
  constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

theorem Args.keep (e : Args p n a b v m s) (fr : SameOutside writes s u) :
    Args p n a b v m u := by
  refine ⟨e.caller.keep (fun i _ _ => fr i (by rw [mem_writes]; omega)), ?_⟩
  cases e.dual
  constructor <;> rw [fr _ (by rw [mem_writes]; decide)] <;> assumption

theorem Live.keep (e : Live p C D R h s) (fr : SameOutside writes s u) : Live p C D R h u := by
  have high (i : ℕ) (hi : 265 ≤ i) := fr i (by rw [mem_writes]; omega)
  exact ⟨e.space, e.args.keep fr, e.represents, e.data.keep e.space (fun i hi _ => high i hi),
    fun i hi => (high i (e.space.high.trans hi)).trans (e.clean i hi)⟩

theorem Live.raw (e : Live p C D R h s) (out : Ports p n a b v m s) : Raw p C D R h s :=
  ⟨e.space, out, e.represents, e.data, e.clean⟩

#print axioms countOps
#print axioms baseOps
#print axioms text
#print axioms code
#print axioms writes
#print axioms window
#print axioms addrWidth
#print axioms budget
#print axioms fee_eq
#print axioms Live.keep

end CVPRelease.RectPorts
