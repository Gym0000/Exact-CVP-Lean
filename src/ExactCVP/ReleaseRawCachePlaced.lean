import ExactCVP.ReleaseRawCacheCost

/-!
# The three consecutive calls in an arbitrary host program

The witness for the middle call includes a physical store for each cache slot.
The same final state witnesses the linked execution and the complete block.
-/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column basis)
open CacheRAM (Charged)

variable {x u f m n w : ℕ} {D : ℤ} {s r t v : State} {P : Program}
  {X : Data m n} {y : Column m}

/-- The actual intermediate states, with no memory substitution at either boundary. -/
structure Stages (P : Program) (s r t v : State) (x u f : ℕ) (D : ℤ)
    (X : Data m n) (y : Column m) (w : ℕ) : Prop where
  setup : Charged (window f m n w) P s r (block setupOps) 12 12 setupWrites
    (Prepared x u f D X y)
  image : At P r.pc (CacheRAM.fullProgram r.pc)
  middle : Charged (window f m n w) P r t CacheRAM.fullText 163 (CacheRAM.fullTicks m n)
    (CacheRAM.fullWrites f (base f m n) m n) (CacheRAM.Complete f x (base f m n) D X y)
  wrote : CacheRAM.Stores P r (CacheRAM.fullTicks m n) (base f m n) n t.mem
  finish : Charged (window f m n w) P t v (block finishOps) 8 8 finishWrites (Next n (base f m n))

theorem stages (h : Input x u f D X y s.mem)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y)
    (pos : 0 < D) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ r t v, Stages P s r t v x u f D X y w := by
  have lay := h.layout.cache w
  obtain ⟨first, body, last⟩ := placement here
  obtain ⟨_, init, ready⟩ := setup_exact h den
  obtain ⟨r, start⟩ := CacheRAM.charge init ready setup_size live first
  have atFull : At P r.pc (CacheRAM.fullProgram r.pc) := by rw [start.next]; exact body
  obtain ⟨_, t, _, _, _, full, stores⟩ := CacheRAM.full_split lay h.layout.sep
    start.result.initial ind small pos (den_fits f m n den) le_rfl start.live atFull
  have atFinish : At P t.pc (GramRAM.code (block finishOps) t.pc) := by
    rw [full.next, start.next]
    exact last
  obtain ⟨_, tail, next⟩ := finish_exact lay full.result.count full.result.base
  obtain ⟨v, done⟩ := CacheRAM.charge tail next finish_size full.live atFinish
  exact ⟨r, t, v, start, atFull, full, stores, done⟩

namespace Stages

variable (h : Stages P s r t v x u f D X y w)
include h

theorem deterministic : run P (ticks m n) s = PMF.pure v := by
  rw [ticks, LinftySVP.Algorithm.run_add, h.setup.deterministic, PMF.pure_bind,
    LinftySVP.Algorithm.run_add, h.middle.deterministic, PMF.pure_bind, h.finish.deterministic]

/-- Every cache word, including a zero, was actually stored at a tick of the whole image. -/
theorem stores (hf : 258 ≤ f) : CacheRAM.Stores P s (ticks m n) (base f m n) n v.mem := by
  intro l hl
  obtain ⟨j, hj, store⟩ := h.wrote l hl
  have lo := (mem_rg.mp hl).1
  unfold base at lo
  refine ⟨12+j, by unfold ticks; omega, ?_⟩
  rw [LinftySVP.Algorithm.run_add, h.setup.deterministic, PMF.pure_bind,
    finish_keep h.finish.frame l (by omega)]
  exact store

/-- From tick 12 onwards the new header pointers stay installed, including
at all intermediate states of the nested cache loops. -/
theorem installed (hf : 258 ≤ f) (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ ticks m n)
    (z : State) (hz : z ∈ (run P k s).support) : Copied x u f z.mem := by
  rw [← Nat.add_sub_of_le lo, LinftySVP.Algorithm.run_add,
    h.setup.deterministic, PMF.pure_bind] at hz
  by_cases early : k-12 ≤ CacheRAM.fullTicks m n
  · exact copied_keep hf h.setup.result.pointers (h.middle.frame_at early hz)
      (SameOutside.refl _ _)
  have mid : CacheRAM.fullTicks m n ≤ k-12 := by omega
  rw [← Nat.add_sub_of_le mid, LinftySVP.Algorithm.run_add,
    h.middle.deterministic, PMF.pure_bind] at hz
  unfold ticks at hi
  exact copied_keep hf h.setup.result.pointers h.middle.frame
    (h.finish.frame_at (by omega) hz)

/-- Identify the end of the composed exact path with the end of the three placed calls. -/
theorem charged (input : Input x u f D X y s.mem)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    Charged (window f m n w) P s v text 183 (ticks m n) (writes f m n)
      (Output x u f D X y w s.mem) := by
  have path := compose h.setup.exactPath h.middle.exactPath h.finish.exactPath
  have post := output_of_frames input ind small den h.setup.result.pointers h.middle.result
    h.finish.result h.middle.frame h.finish.frame path.frame
  obtain ⟨v', done⟩ := CacheRAM.charge path post text_size live here
  have eq : v = v' := by
    have mem : v ∈ (run P (ticks m n) s).support := by rw [h.deterministic]; simp
    rwa [done.deterministic, PMF.mem_support_pure_iff] at mem
  exact eq.symm ▸ done

end Stages

/-- All execution and cost facts refer to the same return state in P. -/
structure Execution (P : Program) (s v : State) (x u f : ℕ) (D : ℤ)
    (X : Data m n) (y : Column m) (w : ℕ) : Prop
    extends Charged (window f m n w) P s v text 183 (ticks m n) (writes f m n)
      (Output x u f D X y w s.mem) where
  calls : ∃ r t, Stages P s r t v x u f D X y w
  stores : CacheRAM.Stores P s (ticks m n) (base f m n) n v.mem
  operands : PrefixBounds P s (ticks m n) (dest f m n) (wordBound m n w f.size s.pc.size)
  clock : v.time ≤ s.time + clockBound m n w f.size s.pc.size
  peakBound : WellFormed s → v.peak ≤ s.peak + 2 * clockBound m n w f.size s.pc.size
  preserved : ∀ k ≤ ticks m n, ∀ z ∈ (run P k s).support, Preserved f m n s.mem z.mem
  installed : ∀ k, 12 ≤ k → k ≤ ticks m n → ∀ z ∈ (run P k s).support, Copied x u f z.mem

theorem placed (h : Input x u f D X y s.mem)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y)
    (pos : 0 < D) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ v, Execution P s v x u f D X y w := by
  obtain ⟨r, t, v, path⟩ := stages h ind small pos den live here
  have whole := path.charged h ind small den live here
  obtain ⟨bounds, time, peak⟩ := polynomial whole
  have hf := h.layout.highFree
  exact ⟨v, whole, ⟨r, t, path⟩, path.stores hf, bounds, time, peak,
    fun _ hk _ hz => preserve hf h.clean (whole.frame_at hk hz), path.installed hf⟩

#print axioms stages
#print axioms Stages.deterministic
#print axioms Stages.stores
#print axioms Stages.installed
#print axioms Stages.charged
#print axioms placed

end CVPRelease.RawCache
