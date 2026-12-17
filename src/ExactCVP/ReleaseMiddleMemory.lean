import ExactCVP.ReleaseMiddleCode

/-! Physical representation and frames of individual stores. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

def encode : Option (Fin u) → ℕ
  | none => 0
  | some i => i.val + 1

theorem encode_le (o : Option (Fin u)) : encode o ≤ u := by
  cases o with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem encode_eq_zero (o : Option (Fin u)) : encode o = 0 ↔ o = none := by
  cases o <;> simp [encode]

/-- The base for the right lane is exactly one array length past the left base. -/
def slot (p : Bases) (x : Fin u) (b : Bool) : ℕ :=
  if b then p.tmp + u + x.val else p.tmp + x.val

theorem slot_mem (p : Bases) (x : Fin u) (b : Bool) : slot p x b ∈ rg p.tmp (2*u) := by
  rw [mem_rg, slot]
  split <;> omega

theorem slot_eq {d : Bool} : slot p x b = slot p y d ↔ x = y ∧ b = d := by
  cases b <;> cases d <;> simp [slot, Fin.ext_iff] <;> omega

theorem slot_ne (p : Bases) (x : Fin u) (b : Bool) : slot p x (!b) ≠ slot p x b := by
  simp [slot_eq]

def Cells (p : Bases) (s : Bank u) (m : Memory) : Prop :=
  ∀ x b, m (slot p x b) = (encode (lane (s x) b) : ℤ)

theorem Cells.zeros (h : Pilot.B.SortZeros m p.tmp (2*u)) :
    Cells (u := u) p (fun _ => .blank) m := by
  intro x b
  have ⟨lo,hi⟩ := mem_rg.mp (slot_mem p x b)
  have eq := h (slot p x b - p.tmp) (by omega)
  rw [Nat.add_sub_of_le lo] at eq
  cases b <;> exact eq

theorem Cells.keep (h : Cells p s m) (high : 257 < p.tmp) (fr : SameOutside regs m v) :
    Cells p s v := by
  intro y d
  have := (mem_rg.mp (slot_mem p y d)).1
  exact (fr _ (by rw [mem_regs]; omega)).trans (h y d)

theorem Cells.write (h : Cells p s m) (high : 257 < p.tmp)
    (fr : SameOutside (insert (slot p x b) regs) m v)
    (here : v (slot p x b) = ((i.val+1 : ℕ) : ℤ)) :
    Cells p (Function.update s x (fill (s x) b i)) v := by
  intro y d
  by_cases hit : y = x ∧ d = b
  · obtain ⟨rfl,rfl⟩ := hit
    rw [Function.update_self, lane_fill, ite_eq_left rfl]
    exact here
  · have lo := (mem_rg.mp (slot_mem p y d)).1
    rw [fr _ (by rw [Finset.mem_insert, slot_eq, mem_regs]; exact not_or.mpr ⟨hit, by omega⟩),
      h y d]
    by_cases eq : y = x
    · subst y
      rw [Function.update_self, lane_fill, ite_eq_right (fun he => hit ⟨rfl,he⟩)]
    · rw [Function.update_of_ne eq]

/-- Each hit occupies three adjacent integer words, with no sentinel encoding. -/
def Triple (m : Memory) (q : ℕ) (h : Hit u) : Prop :=
  m q = (h.1.val : ℤ) ∧ m (q+1) = (h.2.1.val : ℤ) ∧ m (q+2) = (h.2.2.val : ℤ)

def Hits (p : Bases) (hs : List (Hit u)) (m : Memory) : Prop :=
  ∀ l (hl : l < hs.length), Triple m (p.out+3*l) hs[l]

theorem Hits.append {h : Hit u} (old : Hits p hs m)
    (last : Triple m (p.out+3*hs.length) h) : Hits p (hs ++ [h]) m := by
  intro l hl
  by_cases lt : l < hs.length
  · rw [List.getElem_append_left lt]
    exact old l lt
  · have eq : l = hs.length := by simp at hl; omega
    subst l
    simpa using last

theorem Hits.frame (old : Hits p hs m)
    (keep : ∀ q, p.out ≤ q → q < p.out+3*hs.length → v q = m q) : Hits p hs v := by
  intro l hl
  obtain ⟨a,b,c⟩ := old l hl
  exact ⟨(keep _ (by omega) (by omega)).trans a, (keep _ (by omega) (by omega)).trans b,
    (keep _ (by omega) (by omega)).trans c⟩

theorem Hits.keep (old : Hits p hs m) (high : 257 < p.out) (fr : SameOutside regs m v) :
    Hits p hs v :=
  old.frame (fun _ lo _ => fr _ (by rw [mem_regs]; omega))

structure Stored (p : Bases) (s : Bank u) (hs : List (Hit u)) (m : Memory) : Prop where
  cells : Cells p s m
  count : m 22 = (hs.length : ℤ)
  hits : Hits p hs m

structure StateAt (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (k j : ℕ) (s : Bank u) (hs : List (Hit u)) (m : Memory) : Prop where
  data : Input p a side m
  pos : Groups.Position k j m
  stored : Stored p s hs m
  bound : hs.length ≤ k

theorem Stored.keep (h : Stored p s hs m) (sp : Space w p u)
    (fr : SameOutside regs m v) (cnt : v 22 = m 22) : Stored p s hs v :=
  ⟨h.cells.keep sp.tmpHigh fr, cnt.trans h.count, h.hits.keep sp.outHigh fr⟩

theorem Stored.ctrl (h : Stored p s hs m) (sp : Space w p u) :
    Stored p s hs (m.update ctl 1) :=
  h.keep sp ((SameOutside.refl _ _).update ctrl_mem 1) (by simp [show ctl = 256 from rfl])

theorem StateAt.ctrl (h : StateAt p a side k j s hs m) (sp : Space w p u) :
    StateAt p a side k j s hs (m.update ctl 1) := by
  have fr := (SameOutside.refl regs m).update ctrl_mem (1 : ℤ)
  refine ⟨h.data.frame sp (fr.mono regs_sub), ?_, h.stored.ctrl sp, h.bound⟩
  constructor <;> simp [show ctl = 256 from rfl, h.pos.idx, h.pos.rem, h.pos.unit]

/-- Register footprint for one visit, before cursor motion. -/
def work : Finset ℕ := insert ctl (insert 22 (rg 24 9))

theorem mem_work {q : ℕ} : q ∈ work ↔ q = 256 ∨ q = 22 ∨ (24 ≤ q ∧ q < 33) := by
  simp only [work, Finset.mem_insert, show ctl = 256 from rfl, mem_rg]

theorem work_sub : work ⊆ regs := by
  intro q h
  rw [mem_work] at h
  rw [mem_regs]
  omega

def touch (p : Bases) (u n : ℕ) : Finset ℕ := work ∪ rg p.tmp (2*u) ∪ rg p.out (3*n)

theorem touch_sub : touch p u n ⊆ writes p u n :=
  Finset.union_subset_union (Finset.union_subset_union work_sub (Finset.Subset.refl _))
    (Finset.Subset.refl _)

theorem work_touch : work ⊆ touch p u n :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem slot_touch (p : Bases) (x : Fin u) (b : Bool) : slot p x b ∈ touch p u n :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (slot_mem p x b))

end CVPRelease.Middle
