import ExactCVP.ReleaseLayerJoin

/-!
# Allocation above three retained arrays

Only the source intervals need to end below the new allocation. They can
appear in any order and may even overlap if their contents agree.
The table passed to the consumer has no caller-supplied scratch fields.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerInit
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open LayerJoin (Buffers Space MiddleSpace RootSpace)
open RouteKeysRAM (Table)

/-- Logical contents, source addresses and the two scalar parameters. -/
structure Source where
  d : ℕ
  m : ℕ
  j : ℕ
  u : ℕ
  X : Fin u → Vec (15*d+m)
  M : Maps (15*d) m
  R : Fin u → ℕ
  src : ℕ
  mat : ℕ
  paths : ℕ
  p : ℕ
  N : ℕ

namespace Source
variable (a : Source)

abbrev n := 15*a.d+a.m

def table : Table :=
  ⟨a.d,a.m,a.j,a.u,a.X,a.M,a.R,a.src,a.mat,a.paths,a.p,a.p+a.n,a.p+a.n+a.u⟩

/-- The scratch vector and key and side columns precede the ID array.
The scan has c triple slots and t temporary words. -/
def buffers (c t : ℕ) : Buffers :=
  let ids := a.table.flags+a.u
  let home := ids+a.u
  let hits := home+a.u
  let temp := hits+3*c
  let newX := temp+t
  ⟨ids,home,hits,temp,newX,newX+c*a.n⟩

def ids := a.table.flags+a.u
def stop (c t : ℕ) := (a.buffers c t).newR+c
def window (c t : ℕ) : Window :=
  ⟨258,a.stop c t,LayerJoin.width a.table a.N,by decide⟩

abbrev mid := a.buffers a.u (2*a.u)
abbrev top (B : ℕ) := a.buffers B (4*a.u)
abbrev midWindow := a.window a.u (2*a.u)
abbrev topWindow (B : ℕ) := a.window B (4*a.u)

theorem cells (c t : ℕ) :
    a.stop c t = a.p+a.n+4*a.u+4*c+t+c*a.n := by
  simp only [stop,buffers,table]
  omega

theorem middle_cells : a.midWindow.hi = a.p+a.n+a.u*(a.n+10) := by
  change a.stop a.u (2*a.u) = _
  rw [cells]
  ring

theorem root_cells (B : ℕ) :
    (a.topWindow B).hi = a.p+a.n+8*a.u+B*(a.n+4) := by
  change a.stop B (4*a.u) = _
  rw [cells]
  ring

end Source

/-- No order, disjointness, width bounds or writable memory contents. -/
structure Valid (a : Source) : Prop where
  srcHigh : 256 < a.src
  matHigh : 256 < a.mat
  pathsHigh : 256 < a.paths
  srcEnd : a.src+a.u*a.n ≤ a.p
  matEnd : a.mat+15*a.d*a.m ≤ a.p
  pathsEnd : a.paths+a.u ≤ a.p
  positive : 0 < a.N

/-- The only low cells read on entry. The root also reads word 204. -/
structure Input (a : Source) (s : Mem) : Prop where
  dim : s 100 = a.d
  cols : s 101 = a.m
  level : s 102 = a.j
  rows : s 103 = a.u
  src : s 104 = a.src
  mat : s 105 = a.mat
  paths : s 106 = a.paths
  free : s 113 = a.p
  groups : s 114 = a.N
  resident : LayerJoin.Resident a.table s

variable {a : Source} {c t B : ℕ}

theorem Valid.high (h : Valid a) : 256 < a.p :=
  h.pathsHigh.trans_le ((Nat.le_add_right ..).trans h.pathsEnd)

theorem Valid.ids (h : Valid a) : 256 < a.ids := by
  have := h.high
  simp only [Source.ids,Source.table]
  omega

theorem Source.idsEnd (a : Source) (c t : ℕ) : a.ids+a.u ≤ (a.window c t).hi := by
  simp only [window,stop,buffers,ids]
  omega

theorem Valid.room (h : Valid a) (c t : ℕ) : 256 < (a.window c t).hi :=
  h.ids.trans_le ((Nat.le_add_right ..).trans (a.idsEnd c t))

theorem Valid.source (h : Valid a) {q : ℕ} (hq : q ∈ RouteKeysRAM.sources a.table) :
    256 < q ∧ q < a.p := by
  obtain ⟨sx,sm,sr,ex,em,er,_⟩ := h
  simp only [RouteKeysRAM.sources,Finset.mem_union,mem_rg,Source.table,Table.n] at hq
  unfold Source.n at ex
  omega

/-- All requested lengths fit by construction, including when several
consecutive empty intervals have identical base addresses. -/
theorem space (h : Valid a) (c t : ℕ) :
    Space (a.window c t) a.table (a.buffers c t) a.N c t := by
  have hi := h.high
  have wide : a.table.width ≤ (a.window c t).width ∧ a.u.size ≤ (a.window c t).width ∧
      (2*a.N).size ≤ (a.window c t).width := by
    simp only [Source.window,LayerJoin.width_eq]
    exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  obtain ⟨sx,sm,sr,ex,em,er,pos⟩ := h
  unfold Source.n at ex
  refine ⟨?_,.inl ?_,wide.2.1,wide.2.2,pos,?_,?_⟩
  · refine ⟨sx,sm,sr,hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,wide.1⟩
    all_goals try apply Finset.disjoint_left.mpr
    all_goals simp only [RouteKeysRAM.targets,RouteKeysRAM.sources,Finset.mem_union,mem_rg,
      Source.window,Source.stop,Source.buffers,Source.table,Table.n,Source.n]
    all_goals omega
  · simp only [Source.buffers,Source.table,Table.n,Source.n]
    omega
  · constructor
    all_goals try apply Finset.disjoint_left.mpr
    all_goals simp only [EmitPairs.sources,EmitPairs.outputs,Buffers.emit,Finset.mem_union,mem_rg,
      Source.window,Source.stop,Source.buffers,Source.table,Table.n,Source.n]
    all_goals omega
  · apply Finset.disjoint_left.mpr
    simp only [LayerJoin.work,EmitPairs.outputs,Buffers.emit,RouteKeysRAM.sources,Finset.mem_union,
      mem_rg,Source.buffers,Source.table,Table.n,Source.n]
    omega

/-- The existing middle scan reserves address 257. This condition follows
from p ≥ 258, a positive stride, or any nonempty route array. -/
def MiddleHigh (a : Source) := 257 < a.p+a.n

theorem Valid.nonempty (h : Valid a) (hu : 0 < a.u) : MiddleHigh a := by
  have := h.pathsHigh
  have := h.pathsEnd
  unfold MiddleHigh
  omega

theorem middle_high {a : Source} (free : 257 < a.p) : MiddleHigh a :=
  free.trans_le (Nat.le_add_right ..)

theorem Valid.stride (h : Valid a) (pos : 0 < a.n) : MiddleHigh a := by
  have := h.high
  unfold MiddleHigh
  omega

theorem middle_space (h : Valid a) (high : MiddleHigh a) :
    MiddleSpace a.midWindow a.table a.mid a.N := by
  refine ⟨space h _ _,?_⟩
  unfold MiddleHigh at high
  constructor
  · constructor <;> simp only [Source.midWindow,Source.mid,Source.window,Source.stop,Source.buffers,
      Source.table,Buffers.scan,apart] <;> omega
  all_goals simp only [Source.midWindow,Source.mid,Source.window,Source.stop,Source.buffers,
    Source.table,Buffers.scan,apart]
  all_goals omega

/-- This isolates the unique fully empty boundary at the compiler bank.
The lower bound is necessary for the consecutive first key pointer. -/
theorem middle_iff (h : Valid a) :
    LayerJoin.MiddleSpace a.midWindow a.table a.mid a.N ↔ MiddleHigh a := by
  constructor
  · intro layout
    exact layout.scan.keyHigh
  · intro high
    exact middle_space h high

theorem root_space (h : Valid a) (B : ℕ) :
    RootSpace (a.topWindow B) a.table (a.top B) a.N B := by
  refine ⟨space h _ _,?_⟩
  have := h.high
  constructor
  · constructor <;> simp only [Source.topWindow,Source.top,Source.window,Source.stop,Source.buffers,
      Source.table,Buffers.scan,apart] <;> omega
  all_goals simp only [Source.topWindow,Source.top,Source.window,Source.stop,Source.buffers,
    Source.table,Buffers.scan,apart]
  all_goals omega

end CVPRelease.LayerInit
