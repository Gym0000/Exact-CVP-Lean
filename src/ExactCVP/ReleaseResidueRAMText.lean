import ExactCVP.ReleaseResidueRAMWord

/-! A fixed returning fragment. The control cell belongs to the compiler. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

/-- Initialize the countdown, one and the empty product. -/
def powerInit : Ops :=
  [.const r[22] 0, .add r[22] r[210] r[22], .const r[23] 1, .const r[202] 1]

def multiply : Ops := [.mul r[202] r[202] r[221], .sub r[22] r[22] r[23]]
def powerLoop : Text := .whilePos r[22] (block multiply)
def powerText : Text := .seq (block powerInit) powerLoop

def predecessor : Ops := [.sub r[20] r[202] r[23]]

/-- Set up the read-only packer descriptor after counting the bits in T-1. -/
def route : Ops :=
  [.const r[22] 0, .add r[200] r[223] r[22], .add r[201] r[21] r[22]]

def prepare : Text :=
  .seq powerText (.seq (block predecessor) (.seq Setup.sizeText (block route)))

def compareWord : Ops := [.sub r[24] r[202] r[20]]
def keep : Ops := [.add r[203] r[20] r[22]]
def reject : Ops := [.const r[203] 0]

/-- The packer leaves zero in 22. Equality falls through to rejection. -/
def choose : Text := .ifPos r[24] (block keep) (block reject)
def attempt : Text := .seq Draw.packText (.seq (block compareWord) choose)

/-- Keep the selected word intact in 203 and shift a copy in 20. -/
def digitInit : Ops :=
  [.add r[20] r[203] r[22], .add r[21] r[225] r[22], .add r[22] r[210] r[22]]

def putDigit : Ops :=
  [.emod r[24] r[20] r[221], .store r[21] r[24], .ediv r[20] r[20] r[221],
   .add r[21] r[21] r[23], .sub r[22] r[22] r[23]]

def digitLoop : Text := .whilePos r[22] (block putDigit)
def emit : Text := .seq (block digitInit) digitLoop

/-- One straight composition. No edge returns to the packer. -/
def residueText : Text := .seq prepare (.seq attempt emit)

theorem text_size : (lowered residueText).size = 59 := rfl
theorem clean : coinFree (lowered residueText) = true := rfl

def branchTicks (T t : ℕ) := if t < T then 2 else 4

variable {n p H src dst : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
  {x : Tape n H}

def ticks (p : ℕ) (x : Tape n H) :=
  29 + 13*n + 16*width n p + branchTicks (Nat.pow p n) (raw p x)

def budget (n H : ℕ) := 33 + 13*n + 16*(n*(H+17))

theorem ticks_le (small : p < 2 ^ (H+17)) (x : Tape n H) : ticks p x ≤ budget n H := by
  have := width_le n small
  unfold ticks budget branchTicks
  split <;> omega

def scratch : Finset ℕ := Draw.writes ∪ rg 200 4
def digitWrites (dst n : ℕ) : Finset ℕ := Draw.writes ∪ rg dst n
def writes (dst n : ℕ) : Finset ℕ := scratch ∪ rg dst n

@[simp] theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ a = 256 ∨ 20 ≤ a ∧ a < 25 ∨ 200 ≤ a ∧ a < 204 := by
  simp only [scratch, Draw.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg]
  omega

@[simp] theorem mem_writes {a : ℕ} :
    a ∈ writes dst n ↔ a = 256 ∨ 20 ≤ a ∧ a < 25 ∨ 200 ≤ a ∧ a < 204 ∨
      dst ≤ a ∧ a < dst+n := by
  rw [writes, Finset.mem_union, mem_scratch, mem_rg]
  omega

@[simp] theorem mem_digitWrites {a : ℕ} :
    a ∈ digitWrites dst n ↔ a = 256 ∨ 20 ≤ a ∧ a < 25 ∨ dst ≤ a ∧ a < dst+n := by
  simp only [digitWrites, Draw.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg]
  omega

theorem ctrl_mem : ctl ∈ scratch := mem_scratch.mpr (.inl rfl)
theorem draw_sub : Draw.writes ⊆ scratch := Finset.subset_union_left

theorem size_sub : Setup.loopWrites ⊆ scratch := by
  intro a ha
  simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_scratch]
  omega

theorem digit_sub : digitWrites dst n ⊆ writes dst n := Finset.union_subset_union draw_sub le_rfl

/-- The tape is high. Only occupied destination cells need separation, so
a low result buffer is also allowed if it avoids scratch and the ABI. -/
structure Layout (n H src dst : ℕ) : Prop where
  high : 256 < src
  free : ∀ a, dst ≤ a → a < dst+n → a ∉ scratch ∧ (a < 210 ∨ 225 < a)
  apart : Disjoint (rg src (n*(H+17))) (rg dst n)

theorem Layout.of_high (hs : 256 < src) (hd : 256 < dst)
    (sep : src + n*(H+17) ≤ dst ∨ dst+n ≤ src) : Layout n H src dst := by
  refine ⟨hs, fun a ha _ => ⟨?_, by omega⟩, Finset.disjoint_left.mpr ?_⟩
  · rw [mem_scratch]
    omega
  · intro a h g
    rw [mem_rg] at h g
    omega

theorem Layout.abi (l : Layout n H src dst) {a : ℕ} (lo : 210 ≤ a) (hi : a ≤ 225) :
    a ∉ writes dst n := by
  rw [mem_writes]
  have := l.free a
  omega

theorem Layout.tape (l : Layout n H src dst) {j : ℕ} (hj : j < n*(H+17)) :
    src+j ∉ writes dst n := by
  have := l.high
  rw [writes, Finset.mem_union]
  exact not_or.mpr ⟨by rw [mem_scratch]; omega,
    Finset.disjoint_left.mp l.apart (mem_rg.mpr ⟨by omega, by omega⟩)⟩

/-- A caller can supply a larger price window shared with other fragments. -/
structure Bounds (w : Window) (n H src dst : ℕ) : Prop extends Layout n H src dst where
  tapeEnd : src + n*(H+17) ≤ w.hi
  outEnd : dst+n ≤ w.hi
  wide : n*(H+17) + (H+17) + 1 ≤ w.width

theorem Bounds.room (b : Bounds w n H src dst) : 256 < w.hi :=
  b.high.trans_le ((Nat.le_add_right ..).trans b.tapeEnd)

def window (n H src dst : ℕ) : Window :=
  ⟨258, max (src + n*(H+17)) (dst+n), n*(H+17) + (H+17) + 1, by decide⟩

theorem Layout.bounds (l : Layout n H src dst) : Bounds (window n H src dst) n H src dst :=
  ⟨l, le_max_left .., le_max_right .., le_rfl⟩

/-- Registers 220 and 222 are opaque, even their widths are irrelevant. -/
structure Entry (m : LinftySVP.Algorithm.Memory) (p src dst : ℕ) (x : Tape n H) : Prop where
  count : m 210 = (n : ℤ)
  height : m 211 = (H : ℤ)
  modulus : m 221 = (p : ℤ)
  source : m 223 = (src : ℤ)
  target : m 225 = (dst : ℤ)
  tags : Pilot.B.Tagged m src (List.ofFn x)

theorem Entry.frame (e : Entry m p src dst x) (l : Layout n H src dst)
    (fr : SameOutside (writes dst n) m u) : Entry u p src dst x :=
  ⟨(fr _ (l.abi (by decide) (by decide))).trans e.count,
   (fr _ (l.abi (by decide) (by decide))).trans e.height,
   (fr _ (l.abi (by decide) (by decide))).trans e.modulus,
   (fr _ (l.abi (by decide) (by decide))).trans e.source,
   (fr _ (l.abi (by decide) (by decide))).trans e.target,
   fun i => (fr _ (l.tape (by simpa only [List.length_ofFn, tape_length] using i.isLt))).trans
     (e.tags i)⟩

#print axioms residueText
#print axioms ticks
#print axioms budget
#print axioms window
#print axioms Entry.frame

end CVPRelease.ResidueRAM
