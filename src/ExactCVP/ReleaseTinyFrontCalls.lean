import ExactCVP.ReleaseTinyFrontPointers

/-!
# The six calls at their actual program counters

The state flowing out of each part is used verbatim by the next part.
The full trace also records a physical store of every final cache word
and the subsequent adjacency read trace.
-/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open CacheRAM (Charged)
open LinftySVP.Algorithm (run_add)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {P : Program} {s b r z g u v : State}

/-- Charge a path and retain the precise return memory for the next call. -/
private theorem link {W : Window} {p : Text} {k len : ℕ} {E : Finset ℕ}
    {post : Memory → Prop} {mem : Memory}
    (path : ExactRun W p s.mem mem k E) (result : post mem)
    (size : (lowered p).size = len) (live : s.halted = false)
    (here : At P s.pc (GramRAM.code p s.pc)) :
    ∃ v, v.mem = mem ∧ Charged W P s v p len k E post := by
  obtain ⟨v, done⟩ := CacheRAM.charge (post := fun r => r = mem) path rfl size live here
  have eq := done.result
  subst mem
  exact ⟨v, rfl, ⟨⟨done.pc, done.live, result, done.frame, done.targets, done.span⟩,
    done.exactPath, size, done.next, done.deterministic, done.bounds, done.cost, done.peak,
    done.caller⟩⟩

structure Calls (P : Program) (s b r z g u v : State) (a : Bases) (X : Data m n)
    (y : Column m) (D : ℤ) (w : ℕ) (A : Spec.Basis m n) : Prop where
  reset : Charged (window a m n w) P s b (block resetOps) 1 1 resetWrites (CutArgs a m n D)
  projectAt : At P b.pc (ProjectRows.program b.pc)
  project : Charged (window a m n w) P b r ProjectRows.projectText 132 (ProjectRows.ticks m n 0)
    (ProjectRows.writes a m n 0) (ProjectRows.Output a X y D 0)
  save : Charged (window a m n w) P r z (block rawOps) 6 6 rawWrites (Rows a X y D)
  cacheAt : At P z.pc (RawCache.program z.pc)
  cache : RawCache.Execution P z g a.cols a.change (f a m n) D X y w
  cached : Resident a X y D w g.mem
  adapt : Charged (window a m n w) P g u (block checkOps) 6 6 checkWrites (Ready a X y D w)
  checkAt : At P u.pc (AdjCheck.program u.pc)
  check : Charged (window a m n w) P u v AdjCheck.text 30 (AdjCheck.ticks n) AdjCheck.writes
    (AdjCheck.Output (h a m n) (GramRebase.cache D X y) A)
  reads : Chunks.Follows P u (AdjCheck.accessLog (h a m n) (GramRebase.cache D X y))

theorem calls (header : Header c L m n D a n s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (unused : Guest.Clean a.free s.mem)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ b r z g u v, Calls P s b r z g u v a X y D w A := by
  obtain ⟨atReset, atProj, atSave, atCache, atAdapt, atCheck⟩ := placement here
  have ind := rep.independent full
  obtain ⟨b₀, r₀, z₀, copy⟩ := rows_exact header lay data unused pos dim ind small den
  obtain ⟨b, beq, start⟩ := link copy.reset copy.args (len := 1) rfl live atReset
  subst b₀
  have pr : At P b.pc (ProjectRows.program b.pc) := by rw [start.next]; exact atProj
  obtain ⟨r, req, proj⟩ := link copy.project copy.projected ProjectRows.size start.live pr
  subst r₀
  have sv : At P r.pc (GramRAM.code (block rawOps) r.pc) := by
    rw [proj.next, start.next]
    exact atSave
  obtain ⟨z, zeq, save⟩ := link copy.save copy.result (len := 6) rfl proj.live sv
  subst z₀
  have raw : At P z.pc (RawCache.program z.pc) := by
    rw [save.next, proj.next, start.next]
    exact atCache
  obtain ⟨g, cache⟩ := RawCache.placed save.result.input ind small rep.pos den save.live raw
  have cached := resident lay pos save.result cache.result cache.frame
  have ad : At P g.pc (GramRAM.code (block checkOps) g.pc) := by
    rw [cache.next, save.next, proj.next, start.next]
    exact atAdapt
  obtain ⟨_, path, ready⟩ := check_exact lay pos cached
  obtain ⟨u, adapt⟩ := CacheRAM.charge path ready (len := 6) rfl cache.live ad
  have chk : At P u.pc (AdjCheck.program u.pc) := by
    rw [adapt.next, cache.next, save.next, proj.next, start.next]
    exact atCheck
  have l := check_layout lay pos w
  have input := adapt.result.input
  obtain ⟨_, scan, result⟩ := AdjCheck.checked_exact rep full l adapt.result.toResident.streams input
  obtain ⟨v, test⟩ := CacheRAM.charge scan result AdjCheck.text_size adapt.live chk
  exact ⟨b, r, z, g, u, v, start, pr, proj, save, raw, cache, cached, adapt, chk, test,
    AdjCheck.accesses l.high input P u rfl adapt.live chk⟩

namespace Calls

variable (p : Calls P s b r z g u v a X y D w A)
include p

theorem prepared : Prepared a X y D w s.mem b.mem r.mem z.mem g.mem u.mem :=
  ⟨⟨p.reset.exactPath, p.reset.result, p.project.exactPath, p.project.result, p.save.exactPath,
    p.save.result⟩, p.cache.exactPath, p.cache.result, p.adapt.exactPath, p.adapt.result⟩

theorem path : ExactRun (window a m n w) text s.mem v.mem (ticks m n) (writes a m n) :=
  join p.prepared.path p.check.exactPath

theorem rows_law : run P (rowsTicks m n) s = PMF.pure z := by
  rw [rowsTicks, run_add, run_add, p.reset.deterministic, PMF.pure_bind,
    p.project.deterministic, PMF.pure_bind, p.save.deterministic]

theorem cache_law : run P (rowsTicks m n + RawCache.ticks m n) s = PMF.pure g := by
  rw [run_add, p.rows_law, PMF.pure_bind, p.cache.deterministic]

theorem prepare_law : run P (prepareTicks m n) s = PMF.pure u := by
  rw [prepareTicks, run_add, p.cache_law, PMF.pure_bind, p.adapt.deterministic]

theorem deterministic : run P (ticks m n) s = PMF.pure v := by
  rw [ticks, run_add, p.prepare_law, PMF.pure_bind, p.check.deterministic]

theorem stores (lay : Layout L m n a) (pos : 0 < n) :
    CacheRAM.Stores P s (ticks m n) (h a m n) n v.mem := by
  intro l hl
  obtain ⟨j, hj, write⟩ := p.cache.stores l hl
  have high := (regions lay pos).cacheHigh.trans (mem_rg.mp hl).1
  have kept : v.mem l = g.mem l :=
    (p.check.frame l (by rw [AdjCheck.mem_writes]; omega)).trans
      (p.adapt.frame l (by simp only [checkWrites, Finset.mem_insert, Finset.mem_singleton]; omega))
  refine ⟨rowsTicks m n+j, by unfold ticks prepareTicks; omega, ?_⟩
  rw [run_add, p.rows_law, PMF.pure_bind, kept]
  exact write

theorem charged (header : Header c L m n D a n s.mem) (lay : Layout L m n a)
    (unused : Guest.Clean a.free s.mem) (pos : 0 < n) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    Charged (window a m n w) P s v text 358 (ticks m n) (writes a m n)
      (Output a X y D w A t s.mem) := by
  have out := output header lay unused pos rep full den p.adapt.result p.check.result
    p.check.frame p.path.frame
  obtain ⟨v', done⟩ := CacheRAM.charge p.path out text_size live here
  have mem : v ∈ (run P (ticks m n) s).support := by rw [p.deterministic]; simp
  rw [done.deterministic, PMF.mem_support_pure_iff] at mem
  exact mem.symm ▸ done

end Calls

#print axioms calls
#print axioms Calls.prepared
#print axioms Calls.path
#print axioms Calls.deterministic
#print axioms Calls.stores
#print axioms Calls.charged
end CVPRelease.TinyFront
