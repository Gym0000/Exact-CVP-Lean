import ExactCVP.ReleaseDenomRAMArithmetic

/-!
# Two countdowns in a single returning fragment

20 holds one and 21 counts down. The address block puts the two effective
addresses in 22 and 23. Both are dead after the iteration and can be reused
for the data, the quotient and the destination address.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

open RSA.Machine.Primitives (coinFree)

def initOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩,
   .const ⟨220, by decide⟩ 1]

def addrOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨22, by decide⟩ ⟨21, by decide⟩ ⟨21, by decide⟩,
   .add ⟨22, by decide⟩ ⟨211, by decide⟩ ⟨22, by decide⟩,
   .add ⟨23, by decide⟩ ⟨22, by decide⟩ ⟨20, by decide⟩]

def factorOps : Ops :=
  [.load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨220, by decide⟩ ⟨23, by decide⟩ ⟨220, by decide⟩]

def resetOps : Ops :=
  [.mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩]

def scaleOps : Ops :=
  [.load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .load ⟨22, by decide⟩ ⟨22, by decide⟩,
   .ediv ⟨23, by decide⟩ ⟨220, by decide⟩ ⟨23, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩]

def storeOps : Ops :=
  [.add ⟨23, by decide⟩ ⟨212, by decide⟩ ⟨21, by decide⟩,
   .store ⟨23, by decide⟩ ⟨22, by decide⟩]

def factorBody : Text := .seq (block addrOps) (block factorOps)
def scaleBody : Text := .seq (block addrOps) (.seq (block scaleOps) (block storeOps))

def pass1 : Text := .seq (block initOps) (.whilePos ⟨21, by decide⟩ factorBody)
def pass2 : Text := .seq (block resetOps) (.whilePos ⟨21, by decide⟩ scaleBody)

/-- Closed text with no data-dependent code or halt instruction. -/
def denomText : Text := .seq pass1 pass2

def code (pc : ℕ) : Program := fragment ctl (lowered denomText) pc

theorem clean : coinFree (lowered denomText) = true := rfl
theorem code_size : (lowered denomText).size = 30 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 30 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, code_size]

def firstTicks (l : ℕ) := 3 + (l * (6 + 3) + 3)
def secondTicks (l : ℕ) := 1 + (l * (10 + 3) + 3)
def ticks (l : ℕ) := firstTicks l + secondTicks l

theorem ticks_eq (l : ℕ) : ticks l = 22*l + 10 := by
  unfold ticks firstTicks secondTicks
  omega

theorem ticks_linear (l : ℕ) : ticks l ≤ 22*(l+1) := by
  rw [ticks_eq]
  omega

/-- First pass can write the product but no data cell. -/
def firstWrites : Finset ℕ := {20,21,22,23,220,256}

/-- Second pass cannot write the accumulator. -/
def secondWrites (dst l : ℕ) : Finset ℕ := {21,22,23,256} ∪ rg dst l

def writes (dst l : ℕ) : Finset ℕ := firstWrites ∪ rg dst l

theorem mem_first {a : ℕ} :
    a ∈ firstWrites ↔ (20 ≤ a ∧ a ≤ 23) ∨ a = 220 ∨ a = 256 := by
  simp only [firstWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_second {a : ℕ} : a ∈ secondWrites dst l ↔
    (21 ≤ a ∧ a ≤ 23) ∨ a = 256 ∨ (dst ≤ a ∧ a < dst+l) := by
  simp only [secondWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

theorem mem_writes {a : ℕ} : a ∈ writes dst l ↔
    ((20 ≤ a ∧ a ≤ 23) ∨ a = 220 ∨ a = 256) ∨ (dst ≤ a ∧ a < dst+l) := by
  rw [writes, Finset.mem_union, mem_first, mem_rg]

theorem second_subset : secondWrites dst l ⊆ writes dst l := by
  intro a ha
  rw [mem_second] at ha
  rw [mem_writes]
  omega

theorem writes_card (high : 257 < dst) : (writes dst l).card = l + 6 := by
  have disj : Disjoint firstWrites (rg dst l) := by
    apply Finset.disjoint_left.mpr
    intro a h g
    rw [mem_first] at h
    rw [mem_rg] at g
    omega
  rw [writes, Finset.card_union_of_disjoint disj, show firstWrites.card = 6 by decide]
  simp [rg, Nat.add_comm]

/-- Both endpoints are exclusive. The empty intervals may coincide. -/
structure Layout (W : Window) (s dst l : ℕ) : Prop where
  srcLow : 257 < s
  dstLow : 257 < dst
  srcEnd : s + 2*l ≤ W.hi
  dstEnd : dst + l ≤ W.hi
  sep : Disjoint (rg s (2*l)) (rg dst l)

theorem Layout.room (lay : Layout W s dst l) : 256 < W.hi := by
  have := lay.srcLow
  have := lay.srcEnd
  omega

theorem Layout.count (lay : Layout W s dst l) : l ≤ W.hi :=
  (Nat.le_add_left ..).trans lay.dstEnd

structure Args (s dst l : ℕ) (m : Memory) : Prop where
  count : m 210 = (l : ℤ)
  src : m 211 = (s : ℤ)
  dest : m 212 = (dst : ℤ)

structure Ready (s dst : ℕ) (q : Fin l → Pair) (m : Memory) : Prop extends Args s dst l m where
  num : ∀ i : Fin l, m (s+2*i.val) = (q i).num
  den : ∀ i : Fin l, m (s+2*i.val+1) = ((q i).den : ℤ)

theorem Layout.free (lay : Layout W s dst l) {a : ℕ} (lo : s ≤ a) (hi : a < s+2*l) :
    a ∉ writes dst l := by
  have no := Finset.disjoint_left.mp lay.sep (mem_rg.mpr ⟨lo, hi⟩)
  have := lay.srcLow
  rw [mem_rg] at no
  rw [mem_writes]
  omega

theorem Ready.keep (h : Ready s dst q m) (lay : Layout W s dst l)
    (fr : SameOutside (writes dst l) m u) : Ready s dst q u := by
  have := lay.dstLow
  refine ⟨⟨(fr 210 (by rw [mem_writes]; omega)).trans h.count,
    (fr 211 (by rw [mem_writes]; omega)).trans h.src,
    (fr 212 (by rw [mem_writes]; omega)).trans h.dest⟩, ?_, ?_⟩
  · exact fun i => (fr _ (lay.free (by omega) (by omega))).trans (h.num i)
  · exact fun i => (fr _ (lay.free (by omega) (by omega))).trans (h.den i)

#print axioms denomText
#print axioms code
#print axioms ticks
#print axioms clean
#print axioms Ready.keep

end CVPRelease.DenomRAM
