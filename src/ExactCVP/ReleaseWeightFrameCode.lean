import ExactCVP.ReleaseWindowTable
import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseTransfers

/-!
# The persistent shared-table interface

The rank, original rank and cut are saved before the Gram loop consumes
its counters. Register 150 is zero until the positive arm publishes the
actual count from 221. An empty input takes a short arm which allocates
nothing. Its two empty arrays both start at the incoming cursor.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

/-- Save the three dimensions using a freshly written zero. -/
def saveOps : Ops :=
  [.const r[150] 0, .add r[153] r[216] r[150], .add r[154] r[245] r[150],
   .add r[156] r[217] r[150]]

/-- The final addition into 113 skips exactly the inclusive sums. -/
def publishOps : Ops :=
  [.add r[151] r[223] r[150], .add r[152] r[224] r[150],
   .add r[113] r[223] r[221], .add r[150] r[221] r[150]]

def emptyOps : Ops :=
  [.add r[151] r[211] r[150], .add r[152] r[211] r[150], .add r[113] r[211] r[150]]

def positive : Text := .seq joined (block publishOps)
def branch : Text := .ifPos r[233] positive (block emptyOps)
def text : Text := .seq (block saveOps) branch
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem size : (lowered text).size = 466 := rfl
theorem clean : coinFree (lowered text) = true := rfl
theorem length (pc : ℕ) : (program pc).length = 466 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans size

/-- The original joined image is contiguous, followed immediately by the four exports. -/
theorem inside {P : Program} {pc : ℕ} (site : At P pc (program pc)) :
    At P (pc+10) (WindowTable.joinedProgram (pc+10)) ∧
    At P (pc+462) (fragment ctl (lowered (block publishOps)) (pc+462)) := by
  change At P pc (fragment ctl (lowered (.seq (block saveOps) branch)) pc) at site
  have arm : At P (pc+4) (fragment ctl (lowered (.ifPos r[233] positive (block emptyOps)))
      (pc+4)) := site.second
  obtain ⟨_,_,_,pos⟩ := Returning.if_parts arm
  exact ⟨pos.first, pos.second⟩

def saveWrites : Finset ℕ := {150,153,154,156}
def portWrites : Finset ℕ := {113,150,151,152}

/-- Only the low arithmetic bank, the builder descriptors, the compiler
control word and a contiguous allocation may be written by the builder. -/
def scratch (f endp : ℕ) : Finset ℕ :=
  rg 20 29 ∪ rg 200 40 ∪ {256} ∪ Finset.Ico f endp

def allocation (m l k N : ℕ) :=
  if N = 0 then 0 else l*m + m + m*(l-k) + m + N*(l-k) + 5*N

def frontier (f m l k N : ℕ) := f + allocation m l k N
def sumBase (f m l k N : ℕ) := if N = 0 then f else sums (next f m l k N) N
def records (f m l k N : ℕ) := if N = 0 then f else rowBase (base f m l) m (l-k)

def writes (f m l k N : ℕ) :=
  saveWrites ∪ (scratch f (frontier f m l k N) ∪ portWrites)

variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

theorem mem_scratch {i endp : ℕ} : i ∈ scratch f endp ↔
    (20 ≤ i ∧ i < 49) ∨ (200 ≤ i ∧ i < 240) ∨ i = 256 ∨ f ≤ i ∧ i < endp := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton, Finset.mem_Ico]
  omega

theorem mem_writes {i : ℕ} : i ∈ writes f m l k N ↔
    (20 ≤ i ∧ i < 49) ∨ i = 113 ∨ (150 ≤ i ∧ i ≤ 154) ∨ i = 156 ∨
      (200 ≤ i ∧ i < 240) ∨ i = 256 ∨ f ≤ i ∧ i < frontier f m l k N := by
  simp only [writes, saveWrites, portWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_scratch]
  omega

theorem frontier_pos (h : 0 < N) :
    frontier f m l k N = limit (next f m l k N) N := by
  rw [frontier, allocation, ite_eq_right h.ne', next, WeightJoin.limit_eq, base]
  omega

theorem capacity (f m l k N : ℕ) :
    f ≤ frontier f m l k N ∧
    frontier f m l k N ≤ f + (2*(l+1)*m + N*(l+5)) ∧
    sumBase f m l k N + N = frontier f m l k N ∧
    records f m l k N + N*(l-k) + 4*N = sumBase f m l k N := by
  have hm := Nat.mul_le_mul_left m (Nat.sub_le l k)
  have hn := Nat.mul_le_mul_left N (Nat.sub_le l k)
  rw [Nat.mul_comm m l] at hm
  rw [Nat.mul_assoc 2, Nat.succ_mul l m, Nat.mul_add N l 5, Nat.mul_comm N 5]
  by_cases z : N = 0
  · simp [frontier, allocation, sumBase, records, z]
  rw [sumBase, records, ite_eq_right z, ite_eq_right z, frontier_pos (Nat.pos_of_ne_zero z)]
  unfold next limit sums WeightJoin.weights WeightJoin.pairs scoreBase rowBase
    WeightJoin.targetBase base
  omega

/-- No table sizes or output pointers are assumed at entry. -/
structure Saved (l n k : ℕ) (u : Memory) : Prop where
  zero : u 150 = 0
  rank : u 153 = ↑l
  original : u 154 = ↑n
  cut : u 156 = ↑k

/-- All seven fields refer to a single returned memory. -/
structure Ports (f m l k N n : ℕ) (u : Memory) : Prop where
  count : u 150 = ↑N
  cumulative : u 151 = ↑(sumBase f m l k N)
  table : u 152 = ↑(records f m l k N)
  rank : u 153 = ↑l
  original : u 154 = ↑n
  cut : u 156 = ↑k
  free : u 113 = ↑(frontier f m l k N)

#print axioms saveOps
#print axioms publishOps
#print axioms emptyOps
#print axioms text
#print axioms program
#print axioms inside
#print axioms capacity

end CVPRelease.WeightFrame
