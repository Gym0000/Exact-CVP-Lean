import ExactCVP.ReleaseEdgeScore

/-!
# Two fixed returning texts

The scalar text is literally a subterm of the matrix text. Registers 200–204
hold X, Y, d, T and the destination base, in that order. None is written.
The scalar entry uses only 202 and row pointers 27, 28. Its result is in 22.
Cell 256 is the structured compiler's control cell. All other touched low
addresses are listed in the footprints below.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Initialize one, the coordinate countdown and the signed accumulator. -/
def zeroOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨202, by decide⟩ ⟨20, by decide⟩,
   .const ⟨22, by decide⟩ 0]

/-- Predecrement. Both address registers are reused for the loaded words. -/
def loadOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨23, by decide⟩ ⟨27, by decide⟩ ⟨21, by decide⟩,
   .add ⟨24, by decide⟩ ⟨28, by decide⟩ ⟨21, by decide⟩,
   .load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .load ⟨24, by decide⟩ ⟨24, by decide⟩]

/-- Signed accumulation, without division, truncation or a sign encoding. -/
def addOps : Ops :=
  [.add ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨24, by decide⟩,
   .add ⟨24, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .mul ⟨24, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .add ⟨22, by decide⟩ ⟨24, by decide⟩ ⟨22, by decide⟩]

def edgeBody : Text := .seq (block loadOps) (block addOps)

def edgeText : Text := .seq (block zeroOps) (.whilePos ⟨21, by decide⟩ edgeBody)

/-- The outer constant and flat countdown survive each scalar call. -/
def tileInit : Ops :=
  [.const ⟨25, by decide⟩ 1,
   .mul ⟨26, by decide⟩ ⟨203, by decide⟩ ⟨203, by decide⟩]

/-- Decode the next flat offset k as (k / T, k - (k / T) * T).
The guard ensures positive T on entry to this block. -/
def pairOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨25, by decide⟩,
   .ediv ⟨27, by decide⟩ ⟨26, by decide⟩ ⟨203, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨27, by decide⟩ ⟨203, by decide⟩,
   .sub ⟨28, by decide⟩ ⟨26, by decide⟩ ⟨28, by decide⟩]

/-- Turn both row indices into scalar-call descriptors, using the stride in 202. -/
def rowOps : Ops :=
  [.mul ⟨27, by decide⟩ ⟨27, by decide⟩ ⟨202, by decide⟩,
   .add ⟨27, by decide⟩ ⟨200, by decide⟩ ⟨27, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨202, by decide⟩,
   .add ⟨28, by decide⟩ ⟨201, by decide⟩ ⟨28, by decide⟩]

def putOps : Ops :=
  [.add ⟨29, by decide⟩ ⟨204, by decide⟩ ⟨26, by decide⟩,
   .store ⟨29, by decide⟩ ⟨22, by decide⟩]

def tileBody : Text :=
  .seq (.seq (block pairOps) (block rowOps)) (.seq edgeText (block putOps))

/-- A single program independent of all dimensions, addresses and payloads. -/
def tileText : Text := .seq (block tileInit) (.whilePos ⟨26, by decide⟩ tileBody)

theorem edge_clean : coinFree (lowered edgeText) = true := rfl
theorem edge_size : (lowered edgeText).size = 17 := rfl
theorem tile_clean : coinFree (lowered tileText) = true := rfl
theorem tile_size : (lowered tileText).size = 34 := rfl

def edgeWrites : Finset ℕ := rg 20 5 ∪ {256}
def controlWrites : Finset ℕ := rg 20 10 ∪ {256}
def tileWrites (out T : ℕ) : Finset ℕ := controlWrites ∪ rg out (T*T)

theorem mem_edgeWrites {a : ℕ} :
    a ∈ edgeWrites ↔ (20 ≤ a ∧ a < 25) ∨ a = 256 := by
  simp only [edgeWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_controlWrites {a : ℕ} :
    a ∈ controlWrites ↔ (20 ≤ a ∧ a < 30) ∨ a = 256 := by
  simp only [controlWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_tileWrites {a out T : ℕ} :
    a ∈ tileWrites out T ↔ ((20 ≤ a ∧ a < 30) ∨ a = 256) ∨
      (out ≤ a ∧ a < out + T*T) := by
  simp only [tileWrites, Finset.mem_union, mem_controlWrites, mem_rg]

/-- Exact counts. Each positive test and back edge costs three instructions,
as does the final exit. The scalar call includes its own loop exit. -/
def edgeTicks (d : ℕ) := 3 + (d * (9 + 3) + 3)
def pairTicks (d : ℕ) := (4 + 4) + (edgeTicks d + 2)
def tileTicks (T d : ℕ) := 2 + (T*T * (pairTicks d + 3) + 3)

theorem edge_rate (d : ℕ) : edgeTicks d = 12*d + 6 ∧ edgeTicks d ≤ 12*(d+1) := by
  unfold edgeTicks
  omega

theorem tile_rate (T d : ℕ) :
    tileTicks T d = T^2 * (12*d + 19) + 5 ∧ tileTicks T d ≤ 19 * ((T^2+1)*(d+1)) := by
  unfold tileTicks pairTicks edgeTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (T^2*d)]

#print axioms edgeText
#print axioms tileText
#print axioms edge_clean
#print axioms tile_clean
#print axioms tile_rate

end CVPRelease.Edge
