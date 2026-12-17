import ExactCVP.ReleaseColdCacheCost

/-!
# The three physical stages in one host

The entry of the sole full Gram call is at offset 64, after both scans.
The cache site and all of its indirect stores refer to the intermediate
state actually reached by that prefix.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

open CacheRAM (Charged)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
variable {f m n p q w : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {x y z a b : State}

theorem placement {pc : ℕ} (site : At P pc (program pc)) :
    At P pc (GramRAM.code prepare pc) ∧ At P (pc+64) (CacheRAM.fullProgram (pc+64)) ∧
      At P (pc+64+163) (GramRAM.code close (pc+64+163)) :=
  ⟨site.first, site.second.first, site.second.second⟩

structure Stages (P : Program) (x a b y : State) (f w : ℕ) (B : Basis m n)
    (t : Fin m → ℚ) : Prop where
  first : Charged (window f m n w) P x a prepare 64 (packTicks m n + 10) (beforeWrites f m n)
    (AtCall f B t x.mem)
  site : At P a.pc (CacheRAM.fullProgram a.pc)
  gram : Charged (window f m n w) P a b CacheRAM.fullText 163 (CacheRAM.fullTicks m n)
    (CacheRAM.fullWrites (residual f m n) (chart f m n) m n)
    (CacheRAM.Complete (residual f m n) f (chart f m n) (Twice.inputDen B t)
      (columns B t) (rhs B t))
  wrote : CacheRAM.Stores P a (CacheRAM.fullTicks m n) (chart f m n) n b.mem
  last : Charged (window f m n w) P b y close 12 12 closeWrites (Returned f m n x.mem)

theorem stages (h : Input p q f B t x.mem) (full : LinearIndependent ℚ B.col)
    (hw : width B t x.mem ≤ w) (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    ∃ a b y, Stages P x a b y f w B t := by
  obtain ⟨start, mid, endp⟩ := placement here
  obtain ⟨_, first, ready⟩ := prepare_exact h w hw
  obtain ⟨a, enter⟩ := CacheRAM.charge first ready prepare_size live start
  have site : At P a.pc (CacheRAM.fullProgram a.pc) := by rw [enter.next]; exact mid
  have cap : (cvpBits B t).length ≤ w := by unfold width at hw; omega
  obtain ⟨pos, den⟩ := CacheRAM.wire_den B t
  have sep : Disjoint (rg f ((n+1)*m)) (rg (residual f m n) ((n+1)*m)) :=
    apart_disjoint (.inl le_rfl)
  obtain ⟨_, b, _, _, _, body, stores⟩ := CacheRAM.full_split (layout h.high m n w) sep
    enter.result.2 (GramScale.independent B t full) ((CacheRAM.wire_small B t).widen cap)
    pos (den.trans (cap.trans (spare ..))) le_rfl enter.live site
  have after : At P b.pc (GramRAM.code close b.pc) := by
    rw [body.next, enter.next]; exact endp
  obtain ⟨_, last, ret⟩ := close_exact h hw (enter.result.1.keep h.high body.frame) body.result
  obtain ⟨y, done⟩ := CacheRAM.charge (len := 12) last ret rfl body.live after
  exact ⟨a, b, y, enter, site, body, stores, done⟩

namespace Stages
variable (d : Stages P x a b y f w B t)
include d

theorem law : run P (ticks m n) x = PMF.pure y := by
  rw [ticks, LinftySVP.Algorithm.run_add, d.first.deterministic, PMF.pure_bind,
    LinftySVP.Algorithm.run_add, d.gram.deterministic, PMF.pure_bind, d.last.deterministic]

theorem stores (hf : 265 ≤ f) :
    CacheRAM.Stores P x (ticks m n) (chart f m n) n y.mem := by
  intro i hi
  obtain ⟨j, hj, store⟩ := d.wrote i hi
  have lo := (mem_rg.mp hi).1
  have col : f ≤ residual f m n := Nat.le_add_right ..
  have raw : residual f m n ≤ chart f m n := Nat.le_add_right ..
  refine ⟨packTicks m n + 10 + j, by unfold ticks; omega, ?_⟩
  rw [LinftySVP.Algorithm.run_add, d.first.deterministic, PMF.pure_bind,
    d.last.frame i (by simp [closeWrites]; omega)]
  exact store

/-- At every tick of the cache routine the packed source remains readable
and register 231 holds exactly this instance's denominator. -/
theorem during (hf : 265 ≤ f) {j : ℕ} (hj : j ≤ CacheRAM.fullTicks m n)
    (hz : z ∈ (run P (packTicks m n + 10 + j) x).support) :
    GramRAM.Packed z.mem f (columns B t) (rhs B t) ∧
      z.mem 230 = (chart f m n : ℤ) ∧ z.mem 231 = (Twice.inputDen B t : ℤ) := by
  rw [LinftySVP.Algorithm.run_add, d.first.deterministic, PMF.pure_bind] at hz
  exact CacheRAM.full_source (layout hf m n w) (apart_disjoint (.inl le_rfl))
    d.first.result.2 (d.gram.frame_at hj hz)

theorem charged (h : Input p q f B t x.mem) (live : x.halted = false)
    (here : At P x.pc (program x.pc)) :
    Charged (window f m n w) P x y text 239 (ticks m n) (writes f m n) (Output p q f B t x.mem) := by
  have path : ExactRun (window f m n w) text x.mem y.mem (ticks m n) (writes f m n) :=
    (d.first.exactPath.enlarge Finset.subset_union_left).seq
      ((d.gram.exactPath.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
        (d.last.exactPath.enlarge (Finset.subset_union_right.trans Finset.subset_union_right)))
  have out := result h path.frame d.last.result (Chart.of_close h.high d.gram.result d.last.frame)
  obtain ⟨v, run⟩ := CacheRAM.charge path out size_eq live here
  have eq : y = v := by
    have mem : y ∈ (LinftySVP.Algorithm.run P (ticks m n) x).support := by rw [d.law]; simp
    rwa [run.deterministic, PMF.mem_support_pure_iff] at mem
  exact eq.symm ▸ run

end Stages

/-- Arbitrary placement, exact prefix bill, physical stores, and additive
space on the very same execution. -/
structure Execution (P : Program) (x y : State) (p q f w : ℕ) (B : Basis m n)
    (t : Fin m → ℚ) : Prop extends
    Charged (window f m n w) P x y text 239 (ticks m n) (writes f m n) (Output p q f B t x.mem) where
  calls : ∃ a b, Stages P x a b y f w B t
  stores : CacheRAM.Stores P x (ticks m n) (chart f m n) n y.mem
  bill : DenomRAM.Billed P x y (ticks m n)
  operands : PrefixBounds P x (ticks m n) (finish f m n) (wordBound m n w f.size x.pc.size)
  clock : y.time ≤ x.time + ColdCache.cost m n w f.size x.pc.size
  safe : TapeRAM.PrefixSafe P x (ticks m n) (ColdCache.cost m n w f.size x.pc.size) (writes f m n)
  preserved : ∀ j ≤ ticks m n, ∀ z ∈ (run P j x).support, Frame f m n x.mem z.mem

theorem placed (h : Input p q f B t x.mem) (full : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    ∃ y, Execution P x y p q f (width B t x.mem) B t := by
  obtain ⟨a, b, y, d⟩ := stages h full le_rfl live here
  have run := d.charged h live here
  have poly := polynomial run
  exact ⟨y, run, ⟨a, b, d⟩, d.stores h.high,
    QueryRAM.billed run.exactPath clean live here run.deterministic run.live,
    poly.1, poly.2, prefix_safe run poly.2, fun _ hj _ hz => frame h (run.frame_at hj hz)⟩

theorem Execution.continue (r : Execution P x y p q f w B t) (fuel : ℕ) :
    run P (ticks m n + fuel) x = run P fuel y := by
  rw [LinftySVP.Algorithm.run_add, r.deterministic, PMF.pure_bind]

theorem Execution.local_run (r : Execution P x y p q f w B t) {T : ℕ}
    (hc : cost m n w f.size x.pc.size ≤ T) : FlagImage.Local P x y T :=
  ⟨⟨_, (ticks_cost ..).trans hc, r.deterministic⟩,
    r.clock.trans (Nat.add_le_add_left hc _), r.live⟩

#print axioms placement
#print axioms stages
#print axioms Stages.during
#print axioms Stages.stores
#print axioms placed
#print axioms Execution.continue
#print axioms Execution.local_run
end CVPRelease.ColdCache
