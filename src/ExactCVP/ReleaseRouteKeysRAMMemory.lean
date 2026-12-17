import ExactCVP.ReleaseRouteKeysRAMSpec

/-! # The caller frame and the two nested layouts -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

variable {a : Table} {W : Window} {s v : Mem} {p : ℕ} {i : Fin a.u}

/-- Volatile registers of the two nested calls and local arithmetic.
The argument cells for IDs, quota, home, output and scratch are excluded. -/
def low := rg 20 40 ∪ rg 67 7 ∪ rg 210 6 ∪ {200,202,203,206,208,256}
def regs := low ∪ rg 60 7
def writes (a : Table) := regs ∪ targets a
def cell (a : Table) (i : Fin a.u) :=
  low ∪ rg a.tmp a.n ∪ {a.keys+i.val, a.flags+i.val}
def touch (a : Table) (i : Fin a.u) := insert 60 (insert 66 (cell a i))

theorem mem_low : p ∈ low ↔
    (20 ≤ p ∧ p < 60) ∨ (67 ≤ p ∧ p < 74) ∨ (210 ≤ p ∧ p < 216) ∨
    p = 200 ∨ p = 202 ∨ p = 203 ∨ p = 206 ∨ p = 208 ∨ p = 256 := by
  simp only [low,Finset.mem_union,mem_rg,Finset.mem_insert,Finset.mem_singleton,or_assoc]

theorem mem_regs : p ∈ regs ↔
    (20 ≤ p ∧ p < 74) ∨ (210 ≤ p ∧ p < 216) ∨
    p = 200 ∨ p = 202 ∨ p = 203 ∨ p = 206 ∨ p = 208 ∨ p = 256 := by
  rw [regs, Finset.mem_union, mem_low, mem_rg]
  omega

theorem mem_cell : p ∈ cell a i ↔ p ∈ low ∨ p ∈ rg a.tmp a.n ∨
    p = a.keys+i.val ∨ p = a.flags+i.val := by
  simp only [cell,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]

theorem mem_column (base : ℕ) (i : Fin a.u) : base+i.val ∈ rg base a.u :=
  mem_rg.mpr ⟨by omega,by omega⟩

theorem low_regs : low ⊆ regs := Finset.subset_union_left
theorem low_cell : low ⊆ cell a i := fun _ h => mem_cell.mpr (.inl h)
theorem cell_touch : cell a i ⊆ touch a i :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
theorem regs_sub : regs ⊆ writes a := Finset.subset_union_left

theorem touch_sub : touch a i ⊆ writes a := by
  rw [touch,Finset.insert_subset_iff,Finset.insert_subset_iff]
  refine ⟨regs_sub (by rw [mem_regs]; decide),regs_sub (by rw [mem_regs]; decide),?_⟩
  intro p hp
  rw [writes,targets,Finset.mem_union,Finset.mem_union,Finset.mem_union]
  rcases mem_cell.mp hp with h | h | rfl | rfl
  · exact .inl (low_regs h)
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr (mem_column _ i)))
  · exact .inr (.inr (mem_column _ i))

theorem cell_sub : cell a i ⊆ writes a := cell_touch.trans touch_sub

theorem key_sub : KeyRow.writes (a.request i) ⊆ cell a i := by
  intro p hp
  rw [KeyRow.writes,Finset.mem_union] at hp
  apply mem_cell.mpr
  rcases hp with h | h
  · rw [KeyRow.scratch,Finset.mem_union,mem_rg,Finset.mem_singleton] at h
    exact .inl (by rw [mem_low]; omega)
  · exact .inr (.inl h)

theorem pack_sub : PackRows.packWrites (a.keys+i.val) 1 ⊆ cell a i := by
  intro p hp
  rw [PackRows.mem_packWrites] at hp
  rw [mem_cell,mem_low]
  omega

theorem loop_sub : Setup.loopWrites ⊆ low := by
  simp [Setup.loopWrites,Finset.insert_subset_iff,mem_low]

namespace Layout

variable (l : Layout a W)
include l

theorem room : 256 < W.hi := l.tmpHigh.trans_le ((Nat.le_add_right ..).trans l.tmpEnd)

theorem count : a.u ≤ W.hi := (Nat.le_add_left ..).trans l.keysEnd
theorem dim : a.n ≤ W.hi := (Nat.le_add_left ..).trans l.tmpEnd

theorem width : a.coeffBits + a.n + a.j + (a.b + a.pathBits) + 16 ≤ (W.env 0).width :=
  l.wide.trans (by simp [Window.env]; omega)

theorem radix : a.radixBits < (W.env 0).width := by
  unfold Table.radixBits
  have := l.width
  omega

theorem packed : PackRows.wordWidth a.w a.n ≤ (W.env 0).width := by
  have := l.width
  change a.b + a.w + 2 ≤ _
  unfold Table.w RouteKey.residueBits
  omega

theorem target_high (hp : p ∈ targets a) : 256 < p := by
  have := l.tmpHigh
  have := l.keysHigh
  have := l.flagsHigh
  simp only [targets,Finset.mem_union,mem_rg] at hp
  omega

theorem source_high (hp : p ∈ sources a) : 256 < p := by
  have := l.srcHigh
  have := l.matHigh
  have := l.pathsHigh
  simp only [sources,Finset.mem_union,mem_rg] at hp
  omega

theorem protect (hp : p ∈ sources a) : p ∉ writes a := by
  have := l.source_high hp
  have sep := Finset.disjoint_right.mp l.separate hp
  rw [writes,Finset.mem_union,mem_regs]
  rintro (h|h)
  · omega
  · exact sep h

theorem caller (hp : p ≤ 256) (free : p ∉ regs) : p ∉ writes a :=
  fun hit => hp.not_gt (l.target_high ((Finset.mem_union.mp hit).resolve_left free))

theorem bank (lo : 100 ≤ p) (hi : p < 120) : p ∉ writes a :=
  l.caller (by omega) (by rw [mem_regs]; omega)

theorem local_free (lo : 60 ≤ p) (hi : p ≤ 66) : p ∉ cell a i := by
  have := l.tmpHigh
  have := l.keysHigh
  have := l.flagsHigh
  rw [mem_cell,mem_low,mem_rg]
  omega

theorem row_free (lo : 61 ≤ p) (hi : p ≤ 65) : p ∉ touch a i := by
  have free := l.local_free (i := i) (by omega : 60 ≤ p) (by omega)
  rw [touch,Finset.mem_insert,Finset.mem_insert]
  rintro (h|h|h)
  · omega
  · omega
  · exact free h

theorem rowEnd (i : Fin a.u) : a.row i + a.n ≤ W.hi := by
  rw [Table.row, Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i a.n) _).trans l.srcEnd

theorem keyLayout (i : Fin a.u) : KeyRow.Layout (a.request i) W := by
  have sep := Finset.disjoint_union_left.mp l.separate
  have tmp := Finset.disjoint_union_left.mp sep.1
  have src := Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp tmp.1).1
  refine ⟨l.srcHigh.trans_le (Nat.le_add_right ..),l.matHigh,l.tmpHigh,l.rowEnd i,l.matEnd,
    l.tmpEnd,?_,src.2,?_⟩
  · apply Finset.disjoint_left.mpr
    intro p hp hrow
    change p ∈ rg (a.src+i.val*a.n) a.n at hrow
    apply Finset.disjoint_left.mp src.1 hp
    rw [mem_rg] at hrow ⊢
    have := Edge.row_end i a.n
    omega
  · apply le_trans _ l.wide
    change (a.request i).wordBits + a.n + a.j + 16 ≤ a.width
    have := a.word_le i
    unfold Table.width
    omega

theorem packLayout (i : Fin a.u) : PackRows.Layout W a.tmp (a.keys+i.val) 1 a.n := by
  refine ⟨l.tmpHigh,l.keysHigh.trans_le (Nat.le_add_right ..),by simpa using l.tmpEnd,
    by have := l.keysEnd; omega,?_⟩
  rw [one_mul]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  apply Finset.disjoint_left.mp l.tmpKeys hp
  rw [mem_rg] at hq ⊢
  omega

end Layout

theorem Input.keep (h : Input a s) (l : Layout a W) (f : SameOutside (writes a) s v) :
    Input a v := by
  have bank (p : ℕ) (lo : 100 ≤ p) (hi : p < 120) := f p (l.bank lo hi)
  refine ⟨⟨(bank _ (by decide) (by decide)).trans h.dim,
    (bank _ (by decide) (by decide)).trans h.cols,
    (bank _ (by decide) (by decide)).trans h.level,
    (bank _ (by decide) (by decide)).trans h.rows,
    (bank _ (by decide) (by decide)).trans h.src,
    (bank _ (by decide) (by decide)).trans h.mat,
    (bank _ (by decide) (by decide)).trans h.paths,
    (bank _ (by decide) (by decide)).trans h.tmp,
    (bank _ (by decide) (by decide)).trans h.keys,
    (bank _ (by decide) (by decide)).trans h.flags⟩,?_,?_,?_⟩
  · intro t j
    exact (f _ (l.protect (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem a.src t j))))).trans (h.coeff t j)
  · intro t j
    exact (f _ (l.protect (Finset.mem_union_left _ (Finset.mem_union_right _
      (Edge.row_mem a.mat t j))))).trans (h.entry t j)
  · intro t
    exact (f _ (l.protect (Finset.mem_union_right _ (mem_column _ t)))).trans (h.pathsAt t)

end CVPRelease.RouteKeysRAM
