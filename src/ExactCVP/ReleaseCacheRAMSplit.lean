import ExactCVP.ReleaseCacheRAMStores
import ExactCVP.ReleaseCacheRAMWidth

/-! # The Gram and cache boundary inside an arbitrary caller -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open LinftySVP.Algorithm (run)
open Chunks (Follows)

variable {z v : State} {P : Program}

/-- Standalone release with the actual access trace and a proof of a physical
store to every address. The source tables need only be separated from the output. -/
theorem cache_release (lay : Buffers p q a m n)
    (input : Input p q a D X y (GramCore.run X y n) z.mem)
    (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y)
    (pos : 0 < D) (den : bits D ≤ w) (live : z.halted = false)
    (here : At P z.pc (program z.pc)) :
    let S := GramCore.run X y n
    let W := window p q a m n w
    let A := addressBudget p q a m n z.pc
    Runs W text z.mem (ticks m n) (writes a n) (Built p q a D X y S) ∧
    Follows P z (accessLog p q a D X y S) ∧
    ∃ v, Charged W P z v text 69 (ticks m n) (writes a n) (Built p q a D X y S) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P z (ticks m n)
        (limit p q a m n) (operandBudget m n w A) ∧
      v.time ≤ z.time + priceBudget m n w A * ticks m n ∧
      WordsAt v.mem a (words (LevelReuse.extract D X y S)) ∧
      Stores P z (ticks m n) a n v.mem := by
  intro S W A
  have wide : 2*GramActual.field m n w ≤ W.width := by
    change 2*GramActual.field m n w ≤ 3*GramActual.field m n w
    omega
  have size := uniform ind small pos (denominator_fits p q a m n den) wide
  have trace := accesses (lay.layout w) input size P z rfl live here
  obtain ⟨v,done,_⟩ := cache_placed (lay.layout w) input size live here
  have cost := done.polynomial (by decide)
  exact ⟨done.runs,trace,v,done,cost.1,cost.2,done.result.cache.flat,
    follows_stores done.result.cache trace⟩

/-- The 94-instruction prefix includes the real Gram call. The next machine state
is used directly as the initial state for the 69-instruction cache image. -/
theorem full_split (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (fullProgram z.pc)) :
    let S := GramCore.run X y n
    ∃ r v, Charged W P z r prepareText 94 (prepareTicks m n) (prepareWrites p m n)
        (fun u => Input p q a D X y S u ∧ u 214 = S.denom) ∧
      Charged W P r v text 69 (ticks m n) (writes a n) (Built p q a D X y S) ∧
      Follows P r (accessLog p q a D X y S) ∧
      Charged W P z v fullText 163 (fullTicks m n) (fullWrites p a m n) (Complete p q a D X y) ∧
      Stores P z (fullTicks m n) a n v.mem := by
  intro S
  have spare : w ≤ (W.env 0).width := by
    rw [GramActual.field_eq] at wide
    simp only [Window.env]
    omega
  obtain ⟨_,first,args,det⟩ := prepare_exact lay sep h small spare (GramActual.stages ind small wide)
  obtain ⟨r,gram⟩ := charge (post := fun u => Input p q a D X y S u ∧ u 214 = S.denom)
    first ⟨args,det⟩ prepare_size live here.first
  have atCache : At P r.pc (program r.pc) := by rw [gram.pc]; exact here.second
  have size := uniform ind small pos den (by omega)
  obtain ⟨v,cache,_⟩ := cache_placed lay gram.result.1 size gram.live atCache
  have trace := accesses lay gram.result.1 size P r rfl gram.live atCache
  obtain ⟨v',whole,_⟩ := full_placed lay sep h ind small pos den wide live here
  have same : v' = v := by
    have eq := whole.deterministic
    rw [fullTicks,LinftySVP.Algorithm.run_add,gram.deterministic,PMF.pure_bind,cache.deterministic] at eq
    have mem : v' ∈ (PMF.pure v').support := by simp
    rw [← eq,PMF.mem_support_pure_iff] at mem
    exact mem
  subst v'
  refine ⟨r,v,gram,cache,trace,whole,?_⟩
  intro l hl
  obtain ⟨j,hj,store⟩ := follows_stores cache.result.cache trace l hl
  refine ⟨prepareTicks m n+j,Nat.add_lt_add_left hj _,?_⟩
  rw [LinftySVP.Algorithm.run_add,gram.deterministic,PMF.pure_bind]
  exact store

#print axioms cache_release
#print axioms full_split
end CVPRelease.CacheRAM
