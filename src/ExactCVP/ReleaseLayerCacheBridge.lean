import ExactCVP.ReleaseLayerCacheSplit
import ExactCVP.ReleaseTabSelect

/-! # Readback, reindexing for a leaf, and register-only handoffs -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {N : ℕ}

/-- Read the arrays and cache from only the advertised return pointers. -/
theorem Result.readback (h : Result F X y D k u) :
    GramRAM.Packed u (u 180).toNat (columns X y k) (rhs X y k) ∧
    (∀ i : Fin m, ∀ j : Fin (n-k), u ((u 182).toNat+i.val*(u 186).toNat+j.val) =
      u ((u 180).toNat+j.val*m+i.val)) ∧
    (∀ i : Fin m, u ((u 183).toNat+i.val) =
      u ((u 180).toNat+(u 186).toNat*m+i.val)) ∧
    CacheRAM.Materialized (u 184).toNat (cache (u 181) (columns X y k) (rhs X y k)) u ∧
    (u 185).toNat = (u 184).toNat + CacheRAM.cells (u 186).toNat := by
  have p := h.ports
  simp only [p.cols,p.mat,p.vec,p.rank,p.dest,p.den,p.cursor,Int.toNat_natCast]
  exact ⟨h.views.packed,fun i j => (h.views.mat i j).trans (h.views.packed.col j i).symm,
    fun i => (h.views.vec i).trans (h.views.packed.target i).symm,h.materialized,rfl⟩

/-- The rank equality can in particular be the leaf shape n-k = 15*d+r.
Transport changes neither the cache denominator nor any physical word. -/
theorem Result.for_leaf (h : Result F X y D k u)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ n) (eq : n-k = N) :
    Represents (CacheLeaf.suffixData X y eq) (rhs X y k) (u 181)
      (CacheLeaf.suffixBasis A eq) (projectOff A k t) ∧
    LinearIndependent ℚ (CacheLeaf.suffixBasis A eq).col ∧
    GramRAM.Packed u (u 180).toNat (CacheLeaf.suffixData X y eq) (rhs X y k) ∧
    CacheRAM.Materialized (u 184).toNat (CacheLeaf.suffixCache X y D eq) u ∧
    Backsolve.Target (CacheLeaf.suffixCache X y D eq).entries (CacheLeaf.suffixCache X y D eq).target
      (CacheLeaf.suffixBasis A eq) (projectOff A k t) := by
  rw [h.ports.den,h.ports.cols,h.ports.dest,Int.toNat_natCast,Int.toNat_natCast]
  obtain ⟨p,li⟩ := CacheLeaf.suffix rep full hk eq
  refine ⟨p,li,?_,?_,p.read li⟩
  · subst N
    exact h.views.packed
  · subst N
    exact h.materialized

theorem Result.cut (h : Result F X y D k u) (i : ℕ) (hi : i ≤ n-k) :
    u (CacheRAM.cutAddress (cacheBase F m n k) (n-k) i) =
      (GramCore.run (columns X y k) (rhs X y k) i).denom :=
  (h.built.toBuilt.cut hi).2

theorem Result.region (h : Result F X y D k u) (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    Edge.RegionFits u (cacheBase F m n k) (CacheRAM.cells (n-k))
      (GramActual.field m (n-k) (GramActual.field m n (ScaledWeights.basisBits X y) + bits D)) := by
  obtain ⟨p,li⟩ := suffix rep full hk
  obtain ⟨sm,den⟩ := sizes (rep.independent full) (ScaledWeights.basis_small X y) (le_refl (bits D)) k
  exact h.built.toBuilt.region (p.independent li) (sm.widen (Nat.le_add_right ..)) den

/-- Size a register transfer using exactly its source words, ignoring junk. -/
def transferBits (v : Memory) (ls : List Transfers.Link) :=
  (ls.map (fun l => bits (Transfers.read v (Transfers.src l)))).sum

def transferText (ls : List Transfers.Link) : Text := block (Transfers.ops ls)
def transferProgram (ls : List Transfers.Link) := GramRAM.code (transferText ls)
def transferWindow (v : Memory) (ls : List Transfers.Link) :=
  ScheduleRAM.window (transferBits v ls)

theorem transfer_bound (v : Memory) (ls : List Transfers.Link) :
    Transfers.bounded ls (transferBits v ls) v := by
  induction ls with
  | nil => simp [Transfers.bounded]
  | cons a ls ih =>
    intro x hx
    rw [List.mem_cons] at hx
    simp only [transferBits,List.map_cons,List.sum_cons]
    rcases hx with rfl | hx
    · exact Nat.le_add_right ..
    · exact (ih x hx).trans (Nat.le_add_left ..)

theorem transfer_exact {ls : List Transfers.Link} (valid : Transfers.valid ls) (v : Memory) :
    ∃ u, ExactRun (transferWindow v ls) (transferText ls) v u (ls.length+1)
      (Transfers.touched ls) ∧ Transfers.loaded ls v u := by
  obtain ⟨u,chk,out⟩ := Transfers.prepare valid (transfer_bound v ls)
  have path := ExactRun.ofBlock _ chk.safe chk.targets
  rw [chk.out,show (Transfers.ops ls).length = ls.length+1 by simp [Transfers.ops]] at path
  exact ⟨u,path,out⟩

def transferPrice (s : State) (ls : List Transfers.Link) :=
  (transferWindow s.mem ls).unit (s.pc+(lowered (transferText ls)).size) * (ls.length+1)

structure Transfer (P : Program) (s z : State) (ls : List Transfers.Link) : Prop where
  paid : PickRow.Charged (transferWindow s.mem ls) P (transferText ls) s z
    (ls.length+1) (ls.length+1) (transferPrice s ls) (Transfers.touched ls)
  loaded : Transfers.loaded ls s.mem z.mem

theorem transfer_placed {ls : List Transfers.Link} (valid : Transfers.valid ls)
    (free : coinFree (lowered (transferText ls)) = true) (live : s.halted = false)
    (here : At P s.pc (transferProgram ls s.pc)) : ∃ z, Transfer P s z ls := by
  obtain ⟨_,path,out⟩ := transfer_exact valid s.mem
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path.steps path.frame path.writes
  exact ⟨z,ret.charge free le_rfl le_rfl here,mem.symm ▸ out⟩

theorem transfer_keep {ls : List Transfers.Link} (fr : SameOutside (Transfers.touched ls) v u)
    (i : ℕ) (hi : 256 ≤ i) : u i = v i := by
  apply fr
  simp only [Transfers.touched, Transfers.writes, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  rintro (rfl | ⟨x,_,rfl⟩)
  · omega
  · exact (Nat.not_lt_of_le hi) x.1.isLt

theorem Transfer.runs {ls : List Transfers.Link} (h : Transfer P s z ls) :
    Runs (transferWindow s.mem ls) (transferText ls) s.mem (ls.length+1) (Transfers.touched ls)
      (fun u => u = z.mem ∧ Transfers.loaded ls s.mem u) :=
  h.paid.toReturn.runs le_rfl ⟨rfl,h.loaded⟩

#print axioms Result.readback
#print axioms Result.for_leaf
#print axioms Result.cut
#print axioms Result.region
#print axioms transfer_exact
#print axioms transfer_placed
#print axioms Transfer.runs

end CVPRelease.LayerCache
