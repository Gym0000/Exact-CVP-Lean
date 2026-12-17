import ExactCVP.ReleaseLayerJoinReuse

/-!
# A sufficient consecutive layout

The ordered inequalities allow gaps and empty regions. The constructors
below also give gap-free placements using no hit-dependent addresses.
Only the pointer fields of the logical table change.
-/

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

structure Ordered (W : Window) (a : Table) (p : Buffers) (N c t : ℕ) : Prop where
  high : 257 < a.src
  coeff : a.src + a.u*a.n ≤ a.mat
  matrix : a.mat + 15*a.d*a.m ≤ a.paths
  routes : a.paths + a.u ≤ a.tmp
  vector : a.tmp + a.n ≤ a.keys
  keys : a.keys + a.u ≤ a.flags
  flags : a.flags + a.u ≤ p.ids
  ids : p.ids + a.u ≤ p.home
  home : p.home + a.u ≤ p.hits
  triples : p.hits + 3*c ≤ p.temp
  lanes : p.temp + t ≤ p.newX
  outX : p.newX + c*a.n ≤ p.newR
  outR : p.newR + c ≤ W.hi
  wide : width a N ≤ W.width

variable {W : Window} {a : Table} {p : Buffers} {N c t B : ℕ}

theorem Ordered.space (l : Ordered W a p N c t) (pos : 0 < N) : Space W a p N c t := by
  obtain ⟨high,coeff,matrix,routes,vector,keys,flags,ids,home,triples,lanes,outX,outR,wide⟩ := l
  rw [width_eq] at wide
  refine ⟨?_,.inl (by omega),by omega,by omega,pos,?_,?_⟩
  · refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,?_,
      apart_disjoint (.inl vector),apart_disjoint (.inl (by omega)),apart_disjoint (.inl keys),
      by omega⟩
    apply Finset.disjoint_left.mpr
    simp only [RouteKeysRAM.targets,RouteKeysRAM.sources,Finset.mem_union,mem_rg]
    omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,apart_disjoint (.inl outX)⟩
    all_goals try apply Finset.disjoint_left.mpr
    all_goals simp only [EmitPairs.sources,EmitPairs.outputs,Buffers.emit,Finset.mem_union,mem_rg]
    all_goals omega
  · apply Finset.disjoint_left.mpr
    simp only [work,EmitPairs.outputs,Buffers.emit,RouteKeysRAM.sources,Finset.mem_union,mem_rg]
    omega

theorem Ordered.middleSpace (l : Ordered W a p N a.u (2*a.u)) (pos : 0 < N) :
    MiddleSpace W a p N := by
  refine ⟨l.space pos,?_⟩
  obtain ⟨high,coeff,matrix,routes,vector,keys,flags,ids,home,triples,lanes,outX,outR,_⟩ := l
  constructor
  · constructor <;> simp only [Buffers.scan,apart] <;> omega
  all_goals first | omega | (simp only [Buffers.scan,apart]; omega)

theorem Ordered.rootSpace (l : Ordered W a p N B (4*a.u)) (pos : 0 < N) :
    RootSpace W a p N B := by
  refine ⟨l.space pos,?_⟩
  obtain ⟨high,coeff,matrix,routes,vector,keys,flags,ids,home,triples,lanes,outX,outR,_⟩ := l
  constructor
  · constructor <;> simp only [Buffers.scan,apart] <;> omega
  all_goals first | omega | (simp only [Buffers.scan,apart]; omega)

/-- Consecutive data and key-builder intervals beginning at address 258. -/
def compact (a : Table) : Table :=
  let mat := 258 + a.u*a.n
  let paths := mat + 15*a.d*a.m
  let tmp := paths + a.u
  let keys := tmp + a.n
  { a with src := 258, mat := mat, paths := paths, tmp := tmp, keys := keys, flags := keys+a.u }

def buffers (a : Table) (c t : ℕ) : Buffers :=
  let ids := (compact a).flags + a.u
  let home := ids + a.u
  let hits := home + a.u
  let temp := hits + 3*c
  let newX := temp + t
  ⟨ids,home,hits,temp,newX,newX+c*a.n⟩

def window (a : Table) (N c t : ℕ) : Window :=
  ⟨258,(buffers a c t).newR+c,width a N,by decide⟩

theorem consecutive (a : Table) (N c t : ℕ) :
    Ordered (window a N c t) (compact a) (buffers a c t) N c t :=
  ⟨show 257 < 258 by decide,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
    le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem compact_middle (a : Table) (pos : 0 < N) :
    MiddleSpace (window a N a.u (2*a.u)) (compact a) (buffers a a.u (2*a.u)) N :=
  (consecutive ..).middleSpace pos

theorem compact_root (a : Table) (B : ℕ) (pos : 0 < N) :
    RootSpace (window a N B (4*a.u)) (compact a) (buffers a B (4*a.u)) N B :=
  (consecutive ..).rootSpace pos

theorem cells (a : Table) (N c t : ℕ) :
    (window a N c t).hi = 258 + a.u*a.n + 15*a.d*a.m + a.n + 5*a.u + 4*c + t + c*a.n := by
  simp only [window,buffers,compact]
  omega

theorem middle_cells (a : Table) (N : ℕ) :
    (window a N a.u (2*a.u)).hi = 258 + 15*a.d*a.m + a.n + a.u*(2*a.n+11) := by
  rw [cells]
  ring

theorem root_cells (a : Table) (N B : ℕ) :
    (window a N B (4*a.u)).hi = 258 + 15*a.d*a.m + a.n + a.u*(a.n+9) + B*(a.n+4) := by
  rw [cells]
  ring

end CVPRelease.LayerJoin
