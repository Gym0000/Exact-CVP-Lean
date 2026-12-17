import ExactCVP.ReleaseRouteTapeRecord

/-!
# List layout and preservation

The tape and the two dense output arrays may occur in any order above
the control cell. Separation concerns the actual half-open regions. The
capacity proof is independent of the contents of all three regions.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem

variable {W : Window} {m v : Mem} {q d e L p B k u x : ℕ}

/-- L is the stride of a record. d and e are the first free output cells. -/
structure Layout (q d e L u : ℕ) : Prop where
  source : 256 < q
  paths : 256 < d
  marks : 256 < e
  separate : Disjoint (rg q (L*u)) (outputs d e u)
  arrays : Disjoint (rg d u) (rg e u)

/-- The stride itself is computed even for an empty list. -/
structure Room (W : Window) (q d e B p k u : ℕ) : Prop where
  tape : q+recordBits B p k*u ≤ W.hi
  paths : d+u ≤ W.hi
  marks : e+u ≤ W.hi
  stride : recordBits B p k ≤ W.hi
  wide : (k+1)*(p+1) ≤ (W.env 0).width

structure Args (m : Mem) (q d e B p k u : ℕ) : Prop extends Shape m B p k where
  source : m 200 = (q : ℤ)
  count : m 204 = (u : ℤ)
  paths : m 205 = (d : ℤ)
  marks : m 206 = (e : ℤ)

theorem Args.of_ptrs (h : PtrsAt m [q,B,p,k,u,d,e]) : Args m q d e B p k u :=
  ⟨⟨ptrsAt_get h 1 (by simp), ptrsAt_get h 2 (by simp), ptrsAt_get h 3 (by simp)⟩,
    ptrsAt_get h 0 (by simp), ptrsAt_get h 4 (by simp), ptrsAt_get h 5 (by simp),
    ptrsAt_get h 6 (by simp)⟩

/-- Live variables at the top of the list loop. -/
structure Pending (m : Mem) (q d e B p k u : ℕ) : Prop extends Shape m B p k where
  stop : m 20 = (↑(q+recordBits B p k*u : ℕ) : ℤ)
  count : m 27 = (u : ℤ)
  paths : m 28 = (d : ℤ)
  marks : m 29 = (e : ℤ)

theorem mem_work : x ∈ work ↔ x = 256 ∨ 20 ≤ x ∧ x < 30 := by
  simp only [work, Finset.mem_insert, mem_rg]

theorem mem_listWrites :
    x ∈ listWrites d e u ↔ (x = 256 ∨ 20 ≤ x ∧ x < 30) ∨
      (d ≤ x ∧ x < d+u) ∨ (e ≤ x ∧ x < e+u) := by
  simp only [listWrites, outputs, Finset.mem_union, mem_work, mem_rg]

theorem work_sub : work ⊆ listWrites d e u := Finset.subset_union_left

theorem output_sub : outputs (d+1) (e+1) u ⊆ outputs d e (u+1) :=
  Finset.union_subset_union (rg_subset (by omega) (by omega)) (rg_subset (by omega) (by omega))

theorem tail_sub : listWrites (d+1) (e+1) u ⊆ listWrites d e (u+1) :=
  Finset.union_subset_union (Finset.Subset.refl _) output_sub

theorem Layout.tail (lay : Layout q d e L (u+1)) : Layout q (d+1) (e+1) L u := by
  have sub : rg q (L*u) ⊆ rg q (L*(u+1)) := rg_mono (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨lay.source, Nat.lt_succ_of_lt lay.paths, Nat.lt_succ_of_lt lay.marks,
    lay.separate.mono sub output_sub,
    lay.arrays.mono (rg_subset (by omega) (by omega)) (rg_subset (by omega) (by omega))⟩

theorem Room.tail (h : Room W q d e B p k (u+1)) : Room W q (d+1) (e+1) B p k u := by
  obtain ⟨t, r, s, b, w⟩ := h
  rw [Nat.mul_succ] at t
  exact ⟨by omega, by omega, by omega, b, w⟩

theorem Layout.left (lay : Layout q d e L (u+1)) : d ∉ rg e (u+1) :=
  Finset.disjoint_left.mp lay.arrays (mem_rg.mpr ⟨le_rfl, by omega⟩)

theorem Layout.right (lay : Layout q d e L (u+1)) : e ∉ rg d (u+1) :=
  Finset.disjoint_left.mp lay.arrays.symm (mem_rg.mpr ⟨le_rfl, by omega⟩)

theorem Layout.ne (lay : Layout q d e L (u+1)) : d ≠ e := by
  have h := lay.left
  rw [mem_rg] at h
  omega

theorem Layout.first_free (lay : Layout q d e L (u+1)) :
    d ∉ listWrites (d+1) (e+1) u ∧ e ∉ listWrites (d+1) (e+1) u := by
  have hd := lay.paths
  have he := lay.marks
  have left := lay.left
  have right := lay.right
  rw [mem_rg] at left right
  rw [mem_listWrites, mem_listWrites]
  omega

/-- The entire source, including the unread marks, survives every prefix. -/
theorem Layout.preserve (lay : Layout q d e L u) (fr : SameOutside (listWrites d e u) m v)
    (x : ℕ) (hx : x ∈ rg q (L*u)) : v x = m x := by
  have hi := lay.source
  have h := mem_rg.mp hx
  exact fr x (by
    rw [listWrites, Finset.mem_union, mem_work]
    exact not_or.mpr ⟨by omega, Finset.disjoint_left.mp lay.separate hx⟩)

theorem Layout.reg (lay : Layout q d e L u) (fr : SameOutside (listWrites d e u) m v)
    (x : ℕ) (lo : 30 ≤ x) (hi : x < 256) : v x = m x := by
  have hd := lay.paths
  have he := lay.marks
  exact fr x (by rw [mem_listWrites]; omega)

theorem Shape.keep (s : Shape m B p k) (lay : Layout q d e L u)
    (fr : SameOutside (listWrites d e u) m v) : Shape v B p k :=
  ⟨(lay.reg fr 201 (by decide) (by decide)).trans s.mark,
    (lay.reg fr 202 (by decide) (by decide)).trans s.width,
    (lay.reg fr 203 (by decide) (by decide)).trans s.depth⟩

theorem Args.keep (s : Args m q d e B p k u) (lay : Layout q d e L u)
    (fr : SameOutside (listWrites d e u) m v) : Args v q d e B p k u :=
  ⟨s.toShape.keep lay fr, (lay.reg fr 200 (by decide) (by decide)).trans s.source,
    (lay.reg fr 204 (by decide) (by decide)).trans s.count,
    (lay.reg fr 205 (by decide) (by decide)).trans s.paths,
    (lay.reg fr 206 (by decide) (by decide)).trans s.marks⟩

theorem Pending.head (s : Pending m q d e B p k (u+1)) :
    RecordArgs m (q+recordBits B p k*u) B p k :=
  ⟨s.toShape, by rw [s.stop, Nat.mul_succ, Nat.add_assoc]⟩

#print axioms Layout.preserve

end CVPRelease.RouteTape
