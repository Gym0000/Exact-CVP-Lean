import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseSetupCounters

/-! # Fixed text and format of the grid request table

The first pass writes the direct requests. An unconditional triple separates
it from the second pass, whose counter is the number of trials. The CPU
never reads a pair or a previous output word.
-/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives

/-- Three unsigned fields stored as consecutive signed machine words. -/
structure Request where
  kind : ℕ
  x : ℕ
  y : ℕ

def direct (X i : ℕ) : Request := ⟨1, X+2*i, 0⟩
def fallback : Request := ⟨0, 0, 0⟩
def trial (X Y i j : ℕ) : Request := ⟨2, X+2*i, Y+2*j⟩

def hotAt (X Y h N k : ℕ) : Request := trial X Y (k/N/h) (k/N%h)

def count (c h N : ℕ) := c+1+c*h*N

/-- Logical request order, with no identification of equal pairs. -/
def requests (X c Y h N : ℕ) :=
  (List.range c).map (direct X) ++ fallback ::
    (List.range c).flatMap fun i =>
      (List.range h).flatMap fun j => List.replicate N (trial X Y i j)

/-- Signed wire encoding of the whole output. -/
def encode (rs : List Request) : List ℤ :=
  rs.flatMap fun r => [(r.kind:ℤ), (r.x:ℤ), (r.y:ℤ)]

theorem encode_length (rs : List Request) : (encode rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((_ : ℤ) :: _ :: _ :: encode rs).length = _
    simp only [List.length_cons, ih]
    omega

theorem encode_append (rs ts : List Request) :
    encode (rs ++ ts) = encode rs ++ encode ts := List.flatMap_append

/-- Five unchanged input ports. -/
structure Inputs (X c Y h N : ℕ) (s : Memory) : Prop where
  coldBase : s 131 = (X : ℤ)
  cold : s 132 = (c : ℤ)
  hotBase : s 119 = (Y : ℤ)
  hot : s 115 = (h : ℤ)
  copies : s 125 = (N : ℤ)

def startOps : Ops :=
  [.const r[20] 1, .mul r[21] r[132] r[20], .const r[22] 0,
   .mul r[150] r[212] r[20]]

def directOps : Ops :=
  [.const r[23] 1, .add r[24] r[22] r[22], .add r[24] r[131] r[24],
   .const r[25] 0]

def zeroOps : Ops := [.const r[23] 0, .const r[24] 0, .const r[25] 0]

/-- Reset the index, form the trial count and publish the total. -/
def resetOps : Ops :=
  [.mul r[21] r[132] r[115], .mul r[21] r[21] r[125], .const r[22] 0,
   .add r[151] r[132] r[20], .add r[151] r[151] r[21]]

/-- Skip the copy digit, then recover the cold and hot indices. -/
def splitOps : Ops :=
  [.ediv r[26] r[22] r[125], .ediv r[24] r[26] r[115],
   .mul r[25] r[24] r[115], .sub r[25] r[26] r[25]]

def pointerOps : Ops :=
  [.const r[23] 2,
   .add r[24] r[24] r[24], .add r[24] r[131] r[24],
   .add r[25] r[25] r[25], .add r[25] r[119] r[25]]

def pushOps (r : Fin 256) : Ops := [.store r[212] r, .add r[212] r[212] r[20]]

def emit : Text :=
  .seq (.seq (block (pushOps r[23])) (block (pushOps r[24]))) (block (pushOps r[25]))

def advanceOps : Ops := [.sub r[21] r[21] r[20], .add r[22] r[22] r[20]]

def pass (make : Text) : Text :=
  .whilePos r[21] (.seq (.seq make emit) (block advanceOps))

def hotText : Text := .seq (block splitOps) (block pointerOps)

def text : Text :=
  .seq (.seq (.seq (.seq (block startOps) (pass (block directOps)))
    (.seq (block zeroOps) emit)) (block resetOps)) (pass hotText)

def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 57 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 57 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, text_size]

def passTicks (n cost : ℕ) := n * (cost + 6 + 2 + 3) + 3

def ticks (c h N : ℕ) := 4 + passTicks c 4 + (3+6) + 5 + passTicks (c*h*N) 9

theorem ticks_eq (c h N : ℕ) : ticks c h N = 24 + 15*c + 20*(c*h*N) := by
  unfold ticks passTicks
  omega

theorem ticks_le (c h N : ℕ) : ticks c h N ≤ 20*(count c h N+1) := by
  rw [ticks_eq, count]
  omega

/-- Loop-local effects exclude both returned header cells. -/
def region (f n : ℕ) := rg 20 7 ∪ {212,256} ∪ rg f (3*n)
def writes (f T : ℕ) := region f T ∪ {150,151}

theorem mem_region {a f n : ℕ} :
    a ∈ region f n ↔ (20 ≤ a ∧ a < 27) ∨ a = 212 ∨ a = 256 ∨ f ≤ a ∧ a < f+3*n := by
  simp only [region, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_writes {a f T : ℕ} :
    a ∈ writes f T ↔ (20 ≤ a ∧ a < 27) ∨ a = 150 ∨ a = 151 ∨ a = 212 ∨ a = 256 ∨
      f ≤ a ∧ a < f+3*T := by
  simp only [writes, Finset.mem_union, mem_region, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The window is used only for the cost proof. All operands including the
intermediate product before multiplication by N fit its address width. -/
def window (X c Y h N f : ℕ) : Window :=
  ⟨258, X+2*c + (Y+2*h) + N + c*h + (f+3*count c h N), 0, by decide⟩

#print axioms text
#print axioms code
#print axioms count
#print axioms ticks
#print axioms window
#print axioms requests
#print axioms ticks_le

end CVPRelease.TurnTable
