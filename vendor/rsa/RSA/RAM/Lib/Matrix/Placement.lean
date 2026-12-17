module

public import RSA.RAM.Lib.Compose.Sequence
public meta import RSA.Machine.Primitives.Literal

/-! Fixed-size regions with the library's unchanged pointer ABI. Logical slots
distinguish overlapping read-only inputs. Only output and workspace slots can
be changed. -/

@[expose] public section

namespace RSA.RAM.Lib.Matrix

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives
open Compose

inductive Port (s : ℕ) where
  | input (i : Fin s)
  | output
  | work
  deriving DecidableEq

def Port.index : Port s → ℕ
  | .input i => i.val
  | .output => s
  | .work => s+1

def Port.reg (p : Port s) : Fin 256 := bankReg (200+p.index)

def Port.writable : Port s → Prop
  | .input _ => False
  | .output | .work => True

structure Slot (s : ℕ) where
  port : Port s
  off : ℕ
  deriving DecidableEq

def Slot.shift (a : Slot s) (i : ℕ) : Slot s := ⟨a.port, a.off+i⟩

structure Layout (s : ℕ) where
  base : Port s → ℕ
  len : Port s → ℕ

def Layout.addr (l : Layout s) (a : Slot s) : ℕ := l.base a.port + a.off
def Layout.valid (l : Layout s) (a : Slot s) : Prop := a.off < l.len a.port
def Layout.writes (l : Layout s) : Finset ℕ :=
  libraryWrites (l.base .output) (l.len .output) (l.base .work) (l.len .work)

structure Layout.Fits (l : Layout s) (w : Window) : Prop where
  arity : s+2 ≤ 56
  low : ∀ p, 257 < l.base p
  high : ∀ p, l.base p + l.len p ≤ w.hi
  apart : ∀ a b, a ≠ b → a.writable →
    RSA.RAM.Lib.apart (l.base a) (l.len a) (l.base b) (l.len b)

theorem Layout.Fits.room {l : Layout s} {w : Window} (h : l.Fits w) : 257 < w.hi :=
  (h.low .output).trans_le ((Nat.le_add_right ..).trans (h.high .output))

theorem Layout.Fits.addr_lt {l : Layout s} {w : Window} (h : l.Fits w)
    {a : Slot s} (ha : l.valid a) : l.addr a < w.hi :=
  (Nat.add_lt_add_left ha _).trans_le (h.high a.port)

theorem Layout.addr_ge {l : Layout s} (a : Slot s) : l.base a.port ≤ l.addr a :=
  Nat.le_add_right ..

theorem Port.index_lt (p : Port s) : p.index < s+2 := by
  cases p with
  | input i => exact i.isLt.trans (by omega)
  | output | work => simp [Port.index]

theorem Port.reg_val (p : Port s) (h : s+2 ≤ 56) : p.reg.val = 200+p.index := by
  exact Nat.mod_eq_of_lt (by have := p.index_lt; omega)

theorem Layout.Fits.reg_not_mem {l : Layout s} {w : Window} (h : l.Fits w) (p : Port s) :
    p.reg.val ∉ l.writes := by
  have rlo := p.reg_val h.arity
  have rhi := p.reg.isLt
  have hd := h.low .output
  have ht := h.low .work
  simp only [Layout.writes, libraryWrites, Finset.mem_union, mem_temps, mem_rg]
  omega

theorem Layout.Fits.addr_not_temp {l : Layout s} {w : Window} (h : l.Fits w) (a : Slot s) :
    l.addr a ∉ temps := by
  have := (h.low a.port).trans_le (l.addr_ge a)
  simp only [mem_temps]
  omega

theorem Layout.Fits.addr_ne {l : Layout s} {w : Window} (h : l.Fits w) {a b : Slot s}
    (ha : l.valid a) (hb : l.valid b) (write : a.port.writable) (ne : a ≠ b) :
    l.addr a ≠ l.addr b := by
  by_cases same : a.port = b.port
  · intro eq
    have offs : a.off = b.off := Nat.add_left_cancel (by simpa only [Layout.addr, same] using eq)
    exact ne (by cases a; cases b; simp_all)
  · have apart := h.apart a.port b.port same write
    unfold Layout.valid at ha hb
    unfold Layout.addr
    rcases apart with h | h <;> omega

theorem Layout.addr_mem {l : Layout s} {a : Slot s} (ha : l.valid a) (hw : a.port.writable) :
    l.addr a ∈ l.writes := by
  obtain ⟨p, i⟩ := a
  cases p with
  | input => contradiction
  | output => exact Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left ha _⟩))
  | work => exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left ha _⟩)

theorem Layout.temps_subset (l : Layout s) : temps ⊆ l.writes :=
  Finset.subset_union_left.trans Finset.subset_union_left

abbrev Store (s : ℕ) := Slot s → ℤ

def Store.set (σ : Store s) (a : Slot s) (x : ℤ) : Store s := Function.update σ a x

@[simp] theorem Store.set_same (σ : Store s) (a : Slot s) (x : ℤ) : σ.set a x a = x :=
  by exact Function.update_self (β := fun _ : Slot s => ℤ) a x σ

theorem Store.set_other {σ : Store s} {a b : Slot s} (ne : b ≠ a) (x : ℤ) :
    σ.set a x b = σ b := by exact Function.update_of_ne (β := fun _ : Slot s => ℤ) ne x σ

/-- The logical store agrees with physical memory on the declared regions,
including the incoming contents of the destination and work regions. -/
structure Layout.Rep (l : Layout s) (σ : Store s) (m : Memory) : Prop where
  ptr : ∀ p, m p.reg.val = (l.base p : ℤ)
  word : ∀ a, l.valid a → m (l.addr a) = σ a

def Layout.ofBuffers (src : List Buf) (hs : src.length = s) (dst len tmp cap : ℕ) : Layout s where
  base
    | .input i => (src.get (i.cast hs.symm)).p
    | .output => dst
    | .work => tmp
  len
    | .input i => (src.get (i.cast hs.symm)).xs.length
    | .output => len
    | .work => cap

theorem Layout.ofBuffers_fits {src : List Buf} {s dst tmp len cap : ℕ} {w : Window}
    (hs : src.length = s) (h : Placement src dst tmp cap len w) :
    (ofBuffers src hs dst len tmp cap).Fits w := by
  have low (i : Fin s) := (h.srcApart _ (List.get_mem src (i.cast hs.symm))).1
  have high (i : Fin s) := h.srcEnd _ (List.get_mem src (i.cast hs.symm))
  refine ⟨by simpa [layoutPtrs, hs] using h.ptrCount, ?_, ?_, ?_⟩
  · intro p
    cases p
    · exact low _
    · exact h.dstHigh
    · exact h.tmpHigh
  · intro p
    cases p
    · exact high _
    · exact h.dstEnd
    · exact h.tmpEnd
  · intro a b ne write
    cases a with
    | input => contradiction
    | output =>
      cases b with
      | input i => exact apart_symm.mp (h.srcApart _ (List.get_mem src (i.cast hs.symm))).2.1
      | output => contradiction
      | work => exact h.dstTmp
    | work =>
      cases b with
      | input i => exact apart_symm.mp (h.srcApart _ (List.get_mem src (i.cast hs.symm))).2.2
      | output => exact apart_symm.mp h.dstTmp
      | work => contradiction

theorem Layout.ofBuffers_ptr {src : List Buf} {s dst tmp len cap : ℕ} {m : Memory}
    (hs : src.length = s) (count : s+2 ≤ 56) (ptr : PtrsAt m (layoutPtrs src dst tmp)) (p : Port s) :
    m p.reg.val = ((ofBuffers src hs dst len tmp cap).base p : ℤ) := by
  rw [p.reg_val count]
  have bound : p.index < (layoutPtrs src dst tmp).length := by
    simpa [layoutPtrs, hs] using p.index_lt
  have h := ptrsAt_get ptr p.index bound
  cases p with
  | input i =>
    have hi : i.val < src.length := hs ▸ i.isLt
    simpa [layoutPtrs, Port.index, ofBuffers, List.getElem_append_left, hi,
      List.get_eq_getElem] using h
  | output =>
    simpa [layoutPtrs, Port.index, ofBuffers, List.getElem_append_right, hs] using h
  | work =>
    show m (200+(s+1)) = (tmp : ℤ)
    simpa [layoutPtrs, Port.index, ofBuffers, List.getElem_append_right, hs] using h

/-- The incoming bytes can be read as a logical store without assumptions
about cells in the output or the workspace. -/
theorem Layout.ofBuffers_rep {src : List Buf} {s dst tmp len cap : ℕ} {w : Window} {m : Memory}
    (hs : src.length = s) (h : Placement src dst tmp cap len w)
    (ptr : PtrsAt m (layoutPtrs src dst tmp)) :
    let l := ofBuffers src hs dst len tmp cap
    l.Rep (fun a => m (l.addr a)) m :=
  ⟨ofBuffers_ptr hs (ofBuffers_fits hs h).arity ptr, fun _ _ => rfl⟩

end RSA.RAM.Lib.Matrix
