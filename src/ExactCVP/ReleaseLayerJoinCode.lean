import ExactCVP.ReleaseRouteKeysRAM
import ExactCVP.ReleaseEmitPairs
import ExactCVP.ReleasePeelFront

/-!
# Calling convention for a chronological pass followed by emission

The table header stays in 100–109. The caller puts the new row and route
bases in 110 and 111, and twice the number of groups in 112. The ID, home,
hit and lane pointers have their existing ABI positions 201, 207, 209 and
221. Register 204 is an argument only at the root. All other scratch,
including the entire emitter argument bank, can contain arbitrary words.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Image

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

structure Buffers where
  ids : ℕ
  home : ℕ
  hits : ℕ
  temp : ℕ
  newX : ℕ
  newR : ℕ

def Buffers.scan (p : Buffers) (a : Table) : Middle.Bases :=
  ⟨p.home, a.flags, p.hits, p.temp⟩

def Buffers.emit (p : Buffers) (a : Table) : EmitPairs.Bases :=
  ⟨a.src, a.paths, p.hits, p.newX, p.newR⟩

structure Descriptors (p : Buffers) (N : ℕ) (m : Mem) : Prop where
  outX : m 110 = p.newX
  outR : m 111 = p.newR
  divisor : m 112 = ((2*N : ℕ) : ℤ)
  hits : m 209 = p.hits
  temp : m 221 = p.temp

/-- The permutation is unrestricted, including the tie order of equal keys. -/
structure Entry (a : Table) (p : Buffers) (N : ℕ) (xs : List (Fin a.u)) (m : Mem) : Prop where
  input : RouteKeysRAM.Input a m
  args : Descriptors p N m
  stream : RouteKeysRAM.Stream a p.ids p.home xs m

/-- The high addresses written after key generation, excluding the emitter. -/
def work (a : Table) (p : Buffers) (cap lanes : ℕ) :=
  rg p.ids a.u ∪ rg p.home a.u ∪ rg p.hits (3*cap) ∪ rg p.temp lanes

/-- Capacity is chosen from the entry parameters, independently of the
number of hits. Disjointness from the matrix lets us carry it to the next level. -/
structure Space (W : Window) (a : Table) (p : Buffers) (N cap lanes : ℕ) : Prop where
  keys : RouteKeysRAM.Layout a W
  idTmp : apart a.tmp a.n p.ids a.u
  idsFit : a.u.size ≤ W.width
  divFit : (2*N).size ≤ W.width
  positive : 0 < N
  emit : EmitPairs.Layout W (p.emit a) a.u a.n cap
  apartInput : Disjoint (work a p cap lanes ∪ EmitPairs.outputs (p.emit a) a.n cap)
    (RouteKeysRAM.sources a)

structure MiddleSpace (W : Window) (a : Table) (p : Buffers) (N : ℕ) : Prop
    extends Space W a p N a.u (2*a.u) where
  scan : Middle.CallerSpace W (p.scan a) a.keys p.ids a.u

structure RootSpace (W : Window) (a : Table) (p : Buffers) (N B : ℕ) : Prop
    extends Space W a p N B (4*a.u) where
  scan : RootPass.CallerSpace W (p.scan a) a.keys p.ids a.u B

/-- Save B before the root scan debits the quota. -/
def saveOps : Ops := [.const r[219] 0, .add r[219] r[204] r[219]]

def middleCount : Ops := [.const r[212] 0, .add r[212] r[22] r[212]]
def rootCount : Ops := [.sub r[212] r[219] r[204]]

/-- Reload u and compute n = 15*d + m directly from the protected header. -/
def shapeOps : Ops :=
  [.const r[210] 0, .add r[210] r[103] r[210], .const r[211] 15,
   .mul r[211] r[211] r[100], .add r[211] r[211] r[101]]

/-- Use 218 as zero until the very last move. -/
def pointerOps : Ops :=
  [.const r[218] 0, .add r[213] r[104] r[218], .add r[214] r[106] r[218],
   .add r[215] r[209] r[218], .add r[216] r[112] r[218],
   .add r[217] r[110] r[218], .add r[218] r[111] r[218]]

def arguments : Text := .seq (block shapeOps) (block pointerOps)
def adapter : Text := .seq (block middleCount) arguments
def rootAdapter : Text := .seq (block rootCount) arguments
def middle : Text := .seq RouteKeysRAM.withMiddle (.seq adapter EmitPairs.emitPairs)
def root : Text := .seq (block saveOps)
  (.seq RouteKeysRAM.withRoot (.seq rootAdapter EmitPairs.emitPairs))

def middleCode (pc : ℕ) : Image := fragment ctl (lowered middle) pc
def rootCode (pc : ℕ) : Image := fragment ctl (lowered root) pc

theorem middle_clean : coinFree (lowered middle) = true :=
  coinFree_seq RouteKeysRAM.withMiddle_clean (coinFree_seq (a := adapter) rfl EmitPairs.emitPairs_clean)

theorem root_clean : coinFree (lowered root) = true :=
  coinFree_seq (a := block saveOps) rfl (coinFree_seq RouteKeysRAM.withRoot_clean
    (coinFree_seq (a := rootAdapter) rfl EmitPairs.emitPairs_clean))

theorem adapter_size : (lowered adapter).size = 14 := rfl
theorem rootAdapter_size : (lowered rootAdapter).size = 13 := rfl

def middleTicks (a : Table) :=
  (a.clock + (a.radixBits*(65*a.u+27)+70*a.u+24)) + (14 + EmitPairs.ticks a.n a.u)

def rootTicks (a : Table) (B : ℕ) :=
  2 + ((a.clock + (a.radixBits*(65*a.u+27)+61*a.u+20*B+29)) +
    (13 + EmitPairs.ticks a.n B))

/-- These are mathematical names for the produced occurrences. Neither
the lists nor their lengths are part of the entry data. -/
noncomputable def hits (a : Table) :=
  (Chronology.middlePass (Middle.byHome a.key) a.side).out

noncomputable def topHits (a : Table) (B : ℕ) :=
  (Chronology.rootPass (Middle.byHome a.key) a.side B).out

theorem hits_le (a : Table) : (hits a).length ≤ a.u :=
  (Chronology.middlePass_visits ..).2.2

theorem topHits_le (a : Table) (B : ℕ) : (topHits a B).length ≤ B := by
  obtain ⟨_,len,le,_⟩ := Chronology.rootPass_visits (Middle.byHome a.key) a.side B
  exact len.symm.trans_le le

end CVPRelease.LayerJoin
