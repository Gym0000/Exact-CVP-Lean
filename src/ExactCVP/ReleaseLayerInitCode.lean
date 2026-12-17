import ExactCVP.ReleaseLayerInitLayout

/-!
# The fixed setup texts

20 is zero, 21 is one, 22 counts down and 23 addresses one ID.
24 holds the row stride, 25 the capacity and 26 the number of lane words.
27 is used for the two products. Only the three instructions selecting
capacity and lane length differ between the two callers.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Image

namespace CVPRelease.LayerInit

def shapeOps : Ops :=
  [.const r[20] 0, .const r[21] 1, .add r[22] r[103] r[20],
   .const r[24] 15, .mul r[24] r[24] r[100], .add r[24] r[24] r[101],
   .add r[107] r[113] r[20], .add r[112] r[114] r[114]]

def baseOps : Ops :=
  [.add r[108] r[107] r[24], .add r[109] r[108] r[103],
   .add r[201] r[109] r[103], .add r[207] r[201] r[103], .add r[209] r[207] r[103]]

def middleOps : Ops :=
  [.add r[25] r[103] r[20], .const r[26] 2, .mul r[26] r[26] r[103]]

def rootOps : Ops :=
  [.add r[25] r[204] r[20], .const r[26] 4, .mul r[26] r[26] r[103]]

def outputOps : Ops :=
  [.const r[27] 3, .mul r[27] r[27] r[25], .add r[221] r[209] r[27],
   .add r[110] r[221] r[26], .mul r[27] r[25] r[24],
   .add r[111] r[110] r[27], .add r[115] r[111] r[25]]

/-- Store the decremented counter itself, including the final zero. -/
def idOps : Ops :=
  [.sub r[22] r[22] r[21], .add r[23] r[201] r[22], .store r[23] r[22]]

def fill : Text := .whilePos r[22] (block idOps)
def headers (ops : Ops) : Text :=
  .seq (block shapeOps) (.seq (block baseOps) (.seq (block ops) (block outputOps)))

def middle : Text := .seq (headers middleOps) fill
def root : Text := .seq (headers rootOps) fill
def withMiddle : Text := .seq middle LayerJoin.middle
def withRoot : Text := .seq root LayerJoin.root

def code (b : Text) (pc : ℕ) : Image := fragment ctl (lowered b) pc

def ticks (u : ℕ) := 23+(6*u+3)

theorem middle_clean : coinFree (lowered middle) = true := rfl
theorem root_clean : coinFree (lowered root) = true := rfl
theorem withMiddle_clean : coinFree (lowered withMiddle) = true :=
  coinFree_seq middle_clean LayerJoin.middle_clean
theorem withRoot_clean : coinFree (lowered withRoot) = true :=
  coinFree_seq root_clean LayerJoin.root_clean

theorem middle_size : (lowered middle).size = 31 := rfl
theorem root_size : (lowered root).size = 31 := rfl
theorem withMiddle_size : (lowered withMiddle).size = 461 := rfl
theorem withRoot_size : (lowered withRoot).size = 469 := rfl

def shapeRegs : Finset ℕ := {20,21,22,24,107,112}
def baseRegs : Finset ℕ := {108,109,201,207,209}
def capRegs : Finset ℕ := {25,26}
def outRegs : Finset ℕ := {27,221,110,111,115}
def headerRegs := shapeRegs ∪ baseRegs ∪ capRegs ∪ outRegs
def loopRegs : Finset ℕ := {22,23,256}
def fillWrites (ids u : ℕ) := loopRegs ∪ rg ids u
def writes (a : Source) := headerRegs ∪ fillWrites a.ids a.u

theorem mem_loop {q : ℕ} : q ∈ loopRegs ↔ q = 22 ∨ q = 23 ∨ q = 256 := by
  simp only [loopRegs,Finset.mem_insert,Finset.mem_singleton]

theorem mem_header {q : ℕ} : q ∈ headerRegs ↔
    (20 ≤ q ∧ q ≤ 27 ∧ q ≠ 23) ∨ (107 ≤ q ∧ q ≤ 112) ∨ q = 115 ∨
      q = 201 ∨ q = 207 ∨ q = 209 ∨ q = 221 := by
  simp only [headerRegs,shapeRegs,baseRegs,capRegs,outRegs,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_union]
  omega

/-- In particular no output buffer, scratch column, home or lane word
is initialized. 204 is preserved even when its initial value is arbitrary. -/
theorem mem_writes {a : Source} {q : ℕ} : q ∈ writes a ↔
    (20 ≤ q ∧ q ≤ 27) ∨ (107 ≤ q ∧ q ≤ 112) ∨ q = 115 ∨ q = 201 ∨
    q = 207 ∨ q = 209 ∨ q = 221 ∨ q = 256 ∨ (a.ids ≤ q ∧ q < a.ids+a.u) := by
  simp only [writes,fillWrites,Finset.mem_union,mem_header,mem_loop,mem_rg]
  omega

/-- The protected bank, reserved caller words and all retained source cells. -/
def protectedAt (a : Source) (q : ℕ) : Prop :=
  (100 ≤ q ∧ q ≤ 106) ∨ q = 113 ∨ q = 114 ∨ (116 ≤ q ∧ q < 120) ∨
  q ∈ RouteKeysRAM.sources a.table

def Preserved (a : Source) (m v : Mem) := ∀ q, protectedAt a q → v q = m q

variable {a : Source} {m v : Mem}

theorem Valid.excludes (h : Valid a) {q : ℕ} (hq : protectedAt a q) : q ∉ writes a := by
  have high := h.ids
  rw [mem_writes]
  rcases hq with bank | free | groups | save | src
  all_goals try omega
  have := h.source src
  have : a.p ≤ a.ids := by simp only [Source.ids,Source.table]; omega
  omega

theorem Valid.keep (h : Valid a) (fr : SameOutside (writes a) m v) :
    Preserved a m v ∧ v 204 = m 204 := by
  have high := h.ids
  exact ⟨fun q hq => fr q (h.excludes hq),fr _ (by rw [mem_writes]; omega)⟩

theorem Preserved.input (f : Preserved a m v) (h : Input a m) : Input a v := by
  have bank (q : ℕ) (lo : 100 ≤ q) (hi : q ≤ 106) := f q (.inl ⟨lo,hi⟩)
  have src (q : ℕ) (hq : q ∈ RouteKeysRAM.sources a.table) :=
    f q (.inr (.inr (.inr (.inr hq))))
  refine ⟨(bank _ (by decide) (by decide)).trans h.dim,
    (bank _ (by decide) (by decide)).trans h.cols,
    (bank _ (by decide) (by decide)).trans h.level,
    (bank _ (by decide) (by decide)).trans h.rows,
    (bank _ (by decide) (by decide)).trans h.src,
    (bank _ (by decide) (by decide)).trans h.mat,
    (bank _ (by decide) (by decide)).trans h.paths,
    (f _ (.inr (.inl rfl))).trans h.free,(f _ (.inr (.inr (.inl rfl)))).trans h.groups,
    ?_,?_,?_⟩
  · intro i j
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem a.src i j)))).trans (h.resident.coeff i j)
  · intro i j
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Edge.row_mem a.mat i j)))).trans (h.resident.matrix i j)
  · intro i
    exact (src _ (Finset.mem_union_right _ (RouteKeysRAM.mem_column _ i))).trans
      (h.resident.paths i)

end CVPRelease.LayerInit
