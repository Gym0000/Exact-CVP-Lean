import ExactCVP.ReleaseDedupPayload
import ExactCVP.ReleaseGroupSlice
import ExactCVP.ReleaseRecoverRows

/-!
# Two allocations for one resident group

The only additional input beyond the return registers of GroupSlice is 234.
Each pass reserves three r-word buffers, r*m row words and 2*r ID words.
The second allocation starts at the first exclusive end, even when r is zero.
-/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

/-- A read-only interval below the entry frontier. Input intervals may overlap. -/
structure Before (F a len : ℕ) : Prop where
  high : 256 < a
  bound : a + len ≤ F

structure Layout (x y p F r m : ℕ) : Prop where
  mid : Before F x (r*m)
  delta : Before F y (r*m)
  pairs : Before F p (r*2)

/-- No scratch pointer, count of distinct rows, or bit width occurs here. -/
structure Args (x y p F r m : ℕ) (s : Memory) : Prop where
  count : s 22 = (r : ℤ)
  dim : s 210 = (m : ℤ)
  mid : s 231 = (x : ℤ)
  delta : s 232 = (y : ℤ)
  pairs : s 233 = (p : ℤ)
  free : s 234 = (F : ℤ)

structure Input (x y p F : ℕ) {r m : ℕ} (X Y : IntTable r m) (D : IntTable r 2)
    (s : Memory) : Prop where
  args : Args x y p F r m s
  mid : TableAt s x X
  delta : TableAt s y Y
  pairs : TableAt s p D

def positions (F r : ℕ) := F+r+r
def rows (F r : ℕ) := positions F r+r
def payload (F r m : ℕ) := rows F r+r*m
def advance (F r m : ℕ) := payload F r m+r*2
def finish (F r m : ℕ) := advance (advance F r m) r m

def bases (x F r : ℕ) : DistinctRows.Bases :=
  ⟨x, F, F+r, positions F r, rows F r⟩

/-- Install the original count and dimension before borrowing their registers. -/
def enterOps : Ops :=
  [.const r[23] 1, .mul r[211] r[22] r[23], .mul r[212] r[210] r[23],
   .mul r[220] r[233] r[23], .mul r[210] r[231] r[23], .mul r[214] r[234] r[23]]

/-- Advance 234 using the two dimension words. No high word is read here. -/
def allocOps : Ops :=
  [.add r[215] r[214] r[211], .add r[216] r[215] r[211], .add r[217] r[216] r[211],
   .mul r[24] r[211] r[212], .add r[221] r[217] r[24],
   .add r[25] r[211] r[211], .add r[234] r[221] r[25]]

/-- Save the four W' return words, install the Z' source and reuse the frontier. -/
def switchOps : Ops :=
  [.const r[23] 1, .mul r[235] r[22] r[23], .mul r[236] r[217] r[23],
   .mul r[237] r[221] r[23], .mul r[238] r[216] r[23],
   .mul r[210] r[232] r[23], .mul r[214] r[234] r[23]]

def pass : Text := .seq (block allocOps) autoDedup
def dualDedup : Text := .seq (block enterOps) (.seq pass (.seq (block switchOps) pass))
def program (pc : ℕ) : Program := fragment ctl (lowered dualDedup) pc

theorem clean : coinFree (lowered dualDedup) = true := rfl
theorem size : (lowered dualDedup).size = 663 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 663 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def enterRegs : Finset ℕ := {23,211,212,220,210,214}
def allocRegs : Finset ℕ := {215,216,217,24,221,25,234}
def switchRegs : Finset ℕ := {23,235,236,237,238,210,214}

variable {W : Window} {x y p F r m u n a k : ℕ}
  {X Y : IntTable r m} {D : IntTable r 2}

/-- Chronological stream of last positions in a single input table. -/
def kept (X : IntTable r m) := DistinctRows.chosen (dataWidth X) X
def passTicks (X : IntTable r m) := 7 + autoTicksFor r m (dataWidth X) (kept X).length
def ticks (X Y : IntTable r m) := 6 + (passTicks X + (7 + passTicks Y))

def passWrites (x F : ℕ) (X : IntTable r m) :=
  allocRegs ∪ DedupPayload.autoWrites (bases x F r) (payload F r m) r m (kept X).length

def writes (x y F : ℕ) (X Y : IntTable r m) :=
  enterRegs ∪ (passWrites x F X ∪ (switchRegs ∪ passWrites y (advance F r m) Y))

theorem kept_le (X : IntTable r m) : (kept X).length ≤ r :=
  DistinctRows.chosen_length _ _

theorem advance_eq (F r m : ℕ) : advance F r m = F+5*r+r*m := by
  unfold advance payload rows positions
  omega

theorem finish_eq (F r m : ℕ) : finish F r m = F+10*r+2*(r*m) := by
  rw [finish, advance_eq, advance_eq]
  omega

theorem le_advance (F r m : ℕ) : F ≤ advance F r m := by rw [advance_eq]; omega

theorem Before.mono {G : ℕ} (h : Before F a k) (le : F ≤ G) : Before G a k :=
  ⟨h.high, h.bound.trans le⟩

theorem Layout.high (l : Layout x y p F r m) : 256 < F :=
  l.mid.high.trans_le ((Nat.le_add_right ..).trans l.mid.bound)

/-- Derive all disjointness conditions of the underlying sorter and both gathers. -/
theorem pass_layout (hx : Before F x (r*m)) (hp : Before F p (r*2))
    (endpt : advance F r m ≤ W.hi) :
    DedupPayload.Layout W (bases x F r) p (payload F r m) r m := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hp
  unfold advance payload rows positions at endpt
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, Or.inl ?_, ⟨?_, ?_, Or.inl ?_, Or.inl ?_⟩⟩,
    ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [Finset.disjoint_left, DistinctRows.mem_workspace, Finset.mem_union, mem_rg,
      bases, payload, rows, positions]
  all_goals intros; omega

#print axioms enterOps
#print axioms allocOps
#print axioms switchOps
#print axioms pass
#print axioms dualDedup
#print axioms program
#print axioms clean
#print axioms size
#print axioms positions
#print axioms rows
#print axioms payload
#print axioms bases
#print axioms kept
#print axioms passTicks
#print axioms kept_le
#print axioms advance_eq
#print axioms finish_eq
#print axioms le_advance
#print axioms Before.mono
#print axioms Layout.high
#print axioms pass_layout

end CVPRelease.DualDedup
