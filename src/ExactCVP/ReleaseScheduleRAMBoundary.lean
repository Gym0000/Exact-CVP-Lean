import ExactCVP.ReleaseScheduleRAMTraversal

/-! # Boundary cases for product carries, partial blocks, and exhaustion -/
namespace CVPRelease.ScheduleRAM
open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open Split (BlockId schedule)
open FullTile (Locations)

variable {a b c T : ℕ}

/-- At the final pointer all three components are predecessors of their
respective ceilings. This applies simultaneously to three short final blocks. -/
theorem final_id (h : Positive a b c T) :
    ∃ g : BlockId a b c T, (schedule a b c T)[count a b c T - 1]? = some g ∧
      g.1.val + 1 = blocks a T ∧ g.2.1.val + 1 = blocks b T ∧ g.2.2.val + 1 = blocks c T ∧
      g.1.val*T < a ∧ g.2.1.val*T < b ∧ g.2.2.val*T < c := by
  have last {n : ℕ} (hn : 0 < n) : ∃ k : Fin n, k.val + 1 = n :=
    ⟨⟨n-1,by omega⟩,by simp [Nat.sub_add_cancel hn]⟩
  obtain ⟨x,hx⟩ := last (Chunks.block_count_bounds h.ha h.ht).1
  obtain ⟨y,hy⟩ := last (Chunks.block_count_bounds h.hb h.ht).1
  obtain ⟨z,hz⟩ := last (Chunks.block_count_bounds h.hc h.ht).1
  let g : BlockId a b c T := (x,y,z)
  have endInner : y.val * blocks c T + z.val + 1 = slab b c T := by
    rw [Nat.add_assoc,hz,← Nat.succ_mul,Nat.succ_eq_add_one,hy]
    rfl
  have endOuter : rank g + 1 = count a b c T := by
    change x.val * slab b c T + (y.val * blocks c T + z.val) + 1 = _
    rw [Nat.add_assoc,endInner,← Nat.succ_mul,Nat.succ_eq_add_one,hx]
    rfl
  refine ⟨g,?_,hx,hy,hz,nonempty h g⟩
  rw [← endOuter,Nat.add_sub_cancel]
  exact schedule_rank g

namespace Boundary

open FullTile.Boundary (start)

/-- Two adjacent carries in a rectangular schedule. -/
theorem carries :
    (schedule 7 4 8 3)[2]? = some (⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩) ∧
    (schedule 7 4 8 3)[3]? = some (⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩) ∧
    (schedule 7 4 8 3)[5]? = some (⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩) ∧
    (schedule 7 4 8 3)[6]? = some (⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩) := by
  have h : Positive 7 4 8 3 := by constructor <;> decide
  exact ⟨schedule_at h (i := 2) (by decide),schedule_at h (i := 3) (by decide),
    schedule_at h (i := 5) (by decide),schedule_at h (i := 6) (by decide)⟩

/-- All lengths exceed 128 bits and the schedule has over 2^150 entries.
The final blocks contain 1, 2, and T-1 genuine rows respectively. -/
def side : ℕ := Nat.pow 2 128
def ax : ℕ := Nat.pow 2 60
def byRows : ℕ := Nat.pow 2 50
def cz : ℕ := Nat.pow 2 40
def nx := ax*side + 1
def ny := byRows*side + 2
def nz := cz*side + (side-1)
def total := (ax+1)*((byRows+1)*(cz+1))

def finalBlock : BlockId nx ny nz side :=
  (⟨ax,by decide⟩,⟨byRows,by decide⟩,⟨cz,by decide⟩)

theorem enormous :
    count nx ny nz side = total ∧ 2^150 < total ∧
    (schedule nx ny nz side)[total-1]? = some finalBlock ∧
    nx - finalBlock.1.val*side = 1 ∧ ny - finalBlock.2.1.val*side = 2 ∧
    nz - finalBlock.2.2.val*side = side-1 := by
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide⟩
  rw [show total-1 = rank finalBlock by decide]
  exact schedule_rank finalBlock

def highWords (old : ℤ) (k : ℕ) : ℤ :=
  if k = 100 then nx else if k = 101 then ny else if k = 102 then nz else
  if k = 103 then 0 else if k = 104 then side else
  if 108 ≤ k ∧ k ≤ 111 then 258 else if k = 150 then 1 else
  if k = 151 then ((total-1 : ℕ) : ℤ) else if k = 152 then ((ax+1 : ℕ) : ℤ) else
  if k = 153 then ((byRows+1 : ℕ) : ℤ) else if k = 154 then ((cz+1 : ℕ) : ℤ) else
  if k = 155 then (((byRows+1)*(cz+1) : ℕ) : ℤ) else if k = 156 then total else old

theorem high_active (old : ℤ) (pc : ℕ) :
    Active nx ny nz side (total-1) (start 258 pc (highWords old)).mem := by
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,by decide⟩,?_⟩
  all_goals first | rfl | exact (by decide : (0 : ℤ) < 1)

/-- A real 8-tick embedded execution at the last pointer, with arbitrary
old scratch and incumbent, zero coordinate stride, and no schedule traversal. -/
theorem huge_header (old : ℤ) (before after : Program) :
    let s := start 258 before.length (highWords old)
    let H := before ++ code header before.length ++ after
    ∃ t, run H 8 s = PMF.pure t ∧ t.pc = before.length+8 ∧ H[t.pc]? = after[0]? ∧
      FullTile.Descriptors ⟨258,258,258,258⟩ 0 finalBlock t.mem ∧
      t.mem 138 = (ax : ℤ) ∧ t.mem 139 = (byRows : ℤ) ∧ t.mem 140 = (cz : ℤ) ∧
      t.mem 141 = old ∧ t.mem 145 = old ∧ t.mem 150 = 1 ∧
      t.time ≤ s.time + (28+(indexWidth nx ny nz+12)^2)*8 := by
  intro s H
  have h : Positive nx ny nz side := by constructor <;> decide
  have x : Inputs ⟨258,258,258,258⟩ nx ny nz 0 side s.mem := by constructor <;> rfl
  have pl : Guest.Placed H s.pc (code header s.pc) := Dock.placed_between before _ after
  obtain ⟨t,g,mv,out,_,desc,_⟩ := header_handoff h (high_active old before.length) x rfl pl
  have eq := Option.some.inj (out.index.symm.trans enormous.2.2.1)
  subst g
  have pc : t.pc = (before ++ code header before.length).length := by
    rw [List.length_append,code_length,header_size]
    exact mv.next
  refine ⟨t,mv.run_eq,mv.next,?_,desc,out.block.liftX,out.block.liftY,out.block.liftZ,
    mv.frame _ (by decide),mv.frame _ (by decide),mv.frame _ (by decide),mv.paid⟩
  rw [pc,List.getElem?_append_right le_rfl,Nat.sub_self]

#print axioms finalBlock
#print axioms final_id
#print axioms carries
#print axioms enormous
#print axioms huge_header

end Boundary
end CVPRelease.ScheduleRAM
