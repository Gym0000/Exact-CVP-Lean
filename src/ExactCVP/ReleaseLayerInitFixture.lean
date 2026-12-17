import ExactCVP.ReleaseLayerInitArena

/-!
# Dirty test memories

The low bank has no scratch descriptors or prepared count. The heap
starts with the old matrix, the paths, then the rows. All unused cells
in the fixture contain a wide negative sentinel.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit.Tests
open RouteKeysRAM.Tests (sentinel)

/-- No write to the new region is performed by the caller. -/
def cell (a : Source) (B : ℕ) (heap : ℕ → ℤ) (q : ℕ) : ℤ :=
  if q = 100 then a.d
  else if q = 101 then a.m
  else if q = 102 then a.j
  else if q = 103 then a.u
  else if q = 104 then a.src
  else if q = 105 then a.mat
  else if q = 106 then a.paths
  else if q = 113 then a.p
  else if q = 114 then a.N
  else if q = 204 then B
  else if 256 < q then heap q
  else sentinel

noncomputable def seed (a : Source) (B : ℕ) (heap : ℕ → ℤ) : Mem :=
  Finsupp.onFinset (Finset.range 700) (fun q => if q < 700 then cell a B heap q else 0)
    (by intro q h; rw [Finset.mem_range]; by_contra hn; simp [hn] at h)

theorem quota (a : Source) (B : ℕ) (heap : ℕ → ℤ) : seed a B heap 204 = (B : ℤ) := by
  simp only [seed,Finsupp.onFinset_apply]
  rfl

theorem entry {a : Source} {B : ℕ} {heap : ℕ → ℤ}
    (resident : LayerJoin.Resident a.table (seed a B heap)) : Input a (seed a B heap) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,resident⟩ <;>
    simp only [seed,Finsupp.onFinset_apply] <;> rfl

/-- Three signed rows with the nontrivial shear in the first column.
The final occupied address is 322, immediately below the fresh vector. -/
def signed (j : ℕ) : Source :=
  let a := RouteKeysRAM.Tests.signed j
  ⟨1,1,j,3,a.X,a.M,a.R,275,257,272,323,2⟩

def signedHeap (q : ℕ) : ℤ :=
  if q = 257 then 1
  else if q < 272 then 0
  else if q = 272 then 4
  else if q = 273 then 5
  else if q = 274 then 0
  else if q = 275 ∨ q = 291 then -2
  else if q = 307 then -1
  else if q = 290 ∨ q = 306 ∨ q = 322 then 3
  else if q < 323 then 0
  else sentinel

theorem signed_valid (j : ℕ) : Valid (signed j) := by
  constructor <;> simp only [signed,Source.n] <;> decide

theorem high_cell {a : Source} {B q : ℕ} {heap : ℕ → ℤ} (lo : 256 < q) (hi : q < 700) :
    seed a B heap q = heap q := by
  simp only [seed,Finsupp.onFinset_apply,ite_eq_left hi,cell,ite_eq_left lo]
  split_ifs <;> omega

theorem signed_input (j B : ℕ) : Input (signed j) (seed (signed j) B signedHeap) := by
  apply entry
  constructor
  · change ∀ (i : Fin 3) (k : Fin 16), seed (signed j) B signedHeap (275+i.val*16+k.val) =
      (signed 0).X i k
    intro i k
    rw [high_cell (by omega) (by omega)]
    fin_cases i <;> fin_cases k <;> rfl
  · change ∀ (i : Fin 15) (k : Fin 1), seed (signed j) B signedHeap (257+i.val*1+k.val) =
      ((signed 0).M i k).val
    intro i k
    rw [high_cell (by omega) (by omega)]
    revert i k
    decide
  · change ∀ i : Fin 3, seed (signed j) B signedHeap (272+i.val) = ((signed 0).R i : ℤ)
    intro i
    rw [high_cell (by omega) (by omega)]
    revert i
    decide

/-- All three sources are empty. The returned pointer can equal p. -/
def empty (p N : ℕ) : Source :=
  ⟨0,0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,p,p,p,p,N⟩

def dirty (_ : ℕ) := sentinel

theorem empty_valid {p N : ℕ} (hi : 256 < p) (pos : 0 < N) : Valid (empty p N) :=
  ⟨hi,hi,hi,le_rfl,le_rfl,le_rfl,pos⟩

theorem empty_input (p N B : ℕ) : Input (empty p N) (seed (empty p N) B dirty) :=
  entry ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

/-- Zero stride with five paths. Six pairs fit in their root burst. -/
def burst : Source :=
  ⟨0,0,0,5,fun _ k => Fin.elim0 k,fun i => Fin.elim0 i,
    fun i => if i.val < 3 then 0 else 1,262,257,257,262,2⟩

def burstHeap (q : ℕ) : ℤ :=
  if q < 260 then 0 else if q < 262 then 1 else sentinel

theorem burst_valid : Valid burst := by constructor <;> decide

theorem burst_input (B : ℕ) : Input burst (seed burst B burstHeap) := by
  refine entry ⟨fun _ k => Fin.elim0 k,fun i => Fin.elim0 i,?_⟩
  change ∀ i : Fin 5, seed burst B burstHeap (257+i.val) = (burst.R i : ℤ)
  intro i
  rw [high_cell (by omega) (by omega)]
  revert i
  decide

def caller (b : Text) (pc : ℕ) : Image := (List.replicate pc .halt ++ code b pc) ++ [.halt]

noncomputable def initial (m : Mem) (pc : ℕ) : CPU where
  mem := m
  pc := pc
  time := 71
  peak := LinftySVP.Algorithm.space m
  halted := false

theorem placed (b : Text) (pc : ℕ) : At (caller b pc) pc (code b pc) := by
  have h := (LinftySVP.Algorithm.Structured.At.self (caller b pc)).left.right
  simpa only [List.length_replicate,Nat.zero_add] using h

end CVPRelease.LayerInit.Tests
