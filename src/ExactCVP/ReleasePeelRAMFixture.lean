import ExactCVP.ReleasePeelRAMCapacity

/-! # Dirty-memory fixtures with no caller-supplied workspace -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)


namespace Tests
open LayerInit.Tests (seed high_cell initial caller)
open RouteKeysRAM.Tests (sentinel)

/-- Put a deliberately incorrect negative value in the root working
register. The only initial quota is in 116. -/
noncomputable def install (m : Mem) (B : ℕ) := (m.update 204 sentinel).update 116 B

theorem install_entry {a : Source} {m : Mem} (h : Valid a) (e : LayerInit.Input a m) (B : ℕ) :
    Entry a B (install m B) := by
  have same (q : ℕ) (hi : 256 < q) : install m B q = m q := by
    simp [install,Finsupp.update_apply,show q ≠ 204 by omega,show q ≠ 116 by omega]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,resident_keep h e.resident same⟩,?_⟩
  all_goals simp [install,Finsupp.update_apply,e.dim,e.cols,e.level,e.rows,e.src,e.mat,
    e.paths,e.free,e.groups]

/-- A one-coordinate table in an arbitrary caller image. The path
column comes first and there is no matrix storage at d = 0. -/
def single {u : ℕ} (j N : ℕ) (X : Fin u → ℤ) (R : Fin u → ℕ) : Source :=
  ⟨0,1,j,u,fun i _ => X i,fun i => Fin.elim0 i,R,257+u,257,257,257+u+u,N⟩

def heap {u : ℕ} (X : Fin u → ℤ) (R : Fin u → ℕ) (q : ℕ) : ℤ :=
  if h : q-257 < u then R ⟨q-257,h⟩
  else if h : q-(257+u) < u then X ⟨q-(257+u),h⟩
  else sentinel

variable {u j N : ℕ} {X : Fin u → ℤ} {R : Fin u → ℕ}

noncomputable def memory (j N B : ℕ) (X : Fin u → ℤ) (R : Fin u → ℕ) :=
  install (seed (single j N X R) 0 (heap X R)) B

theorem single_valid (j : ℕ) (pos : 0 < N) (X : Fin u → ℤ) (R : Fin u → ℕ) :
    Valid (single j N X R) := by
  constructor <;> simp only [single,Source.n] <;> omega

theorem single_input (j B : ℕ) (pos : 0 < N) (bound : u ≤ 220)
    (X : Fin u → ℤ) (R : Fin u → ℕ) :
    Entry (single j N X R) B (memory j N B X R) := by
  apply install_entry (single_valid j pos X R)
  apply LayerInit.Tests.entry
  refine ⟨?_,fun i => Fin.elim0 i,?_⟩
  · change ∀ (i : Fin u) (l : Fin 1),
      seed (single j N X R) 0 (heap X R) (257+u+i.val*1+l.val) = X i
    intro i l
    rw [high_cell (by omega) (by omega)]
    rw [heap,dite_eq_right (by omega),dite_eq_left (by omega)]
    exact congrArg X (Fin.ext (by dsimp; omega))
  · change ∀ i : Fin u, seed (single j N X R) 0 (heap X R) (257+i.val) = (R i : ℤ)
    intro i
    rw [high_cell (by omega) (by omega)]
    rw [heap,dite_eq_left (by omega)]
    exact congrArg (fun t => (R t : ℤ)) (Fin.ext (by dsimp; omega))

def image (pc : ℕ) := caller program pc

theorem located (pc : ℕ) : At (image pc) pc (code pc) := LayerInit.Tests.placed program pc

def burstX (i : Fin 5) : ℤ := 2*(i.val : ℤ)-6
def burstR (i : Fin 5) : ℕ := if i.val < 3 then 0 else 1
def burst := single 0 2 burstX burstR

/-- The larger of two left keys closes first. At the root their
chronological order is visible in the unequal signed results. -/
def mixedX (i : Fin 6) : ℤ :=
  if i.val = 0 then 6 else if i.val = 1 then -6 else if i.val = 4 then -2 else 2

def mixedR (i : Fin 6) : ℕ :=
  if i.val = 0 then 2 else if i.val = 1 then 0 else if i.val = 2 then 6
  else if i.val = 3 then 3 else if i.val = 4 then 1 else 7

def mixed := single 1 2 mixedX mixedR

def octetX (i : Fin 8) : ℤ := 2*(i.val : ℤ)-8
def octetR (i : Fin 8) := i.val
def octet := single 2 1 octetX octetR

/-- A zero-stride, zero-row table right at the minimum free pointer. -/
def blank (j : ℕ) : Source := { LayerInit.Tests.empty 258 (2^80) with j := j }

theorem blank_valid (j : ℕ) : Valid (blank j) := by
  constructor <;> simp only [blank,LayerInit.Tests.empty,Source.n] <;> decide

theorem blank_input (j B : ℕ) :
    Entry (blank j) B (install (seed (blank j) 0 LayerInit.Tests.dirty) B) :=
  install_entry (blank_valid j) (LayerInit.Tests.entry
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩) B

#print axioms single_input
#print axioms blank_input
#print axioms image

end Tests
end CVPRelease.PeelRAM
