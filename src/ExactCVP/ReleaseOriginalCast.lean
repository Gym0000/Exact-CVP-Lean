import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseGeneralForest
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseOriginalCastBoundary

/-!
# Original rank at a placed root forest

* `bind_eq` identifies the result of the typed builder followed by `law`
  with `GeneralForest.run` at rank n. The builder receives confidence
  6 + logarithm n. The root controller uses the count for confidence 4.
  See also `bind_run`, `spine_eq` and `list_eq`.
* `placed` takes the feed and context. `execute` and `release` derive them
  from original-rank words. The positive denominator at the end of the
  original cache proves separation from the incoming clean frontier.
* `prefixText` compiles to the first 760 instructions. `Prefix.library`
  certifies this deterministic part. The following random switch runs
  on the same host and the resulting stage returns live at PC + 4078.
  `Prefix.coupled` identifies both exit distributions up to the exact
  tick offset. The old child can be empty, including at a cut of zero.
* `compose` accepts an arbitrary physical builder and takes the maximum
  actual price over its reachable exits. `compose_le` accepts a supplied
  bound. Neither theorem implements the builder or performs list cleanup.
* `relocated` realizes the input over arbitrary dirty memory.
  `Boundary.both` tests both child counts at depth zero. `Boundary.zero_cut`
  checks a repeated full-width row at a zero cut.

Compile the ReleaseOriginalCast suffixes Rank, Law, Input, Space, Stage,
Compose, Path, Text, Prefix, Switch, Resident, Boundary and then this file.
-/

namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory run run_add space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Window)
open LinftySVP.Layered.Main.Impl.Kit (Steps)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis)
open SpineLaw (Rows rank)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open RecPlan (fair)

variable {m n d a f g ch G k : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s z u : State} {P : Program} {hd : 15*d ≤ n}

/-- Every supported exit has traversed the very prefix certified by
the deterministic library judgment, including when host code follows it. -/
theorem Prefix.traversed {w : Window} {h : Input B t q d a f g ch G C s}
    (r : Prefix hd h w k z) (site : Guest.Placed P s.pc (LayerTables.original s.pc))
    {j : ℕ} (seen : u ∈ (run P j s).support) (pc : u.pc = s.pc+4078) :
    k ≤ j ∧ u ∈ (run P (j-k) z).support := by
  unfold LayerTables.original at site
  have here := Compile.placed_left site
  obtain ⟨ret,localRun⟩ := r.host P here
  obtain ⟨short,_⟩ := r.host _ (EndLeaf.short_at _ _)
  have inside := EndLeaf.local_control (count := k) here
    (fun _ hi _ hy => MatVec.live_prefix short localRun.live hi hy)
  have le : k ≤ j := by
    by_contra! lt
    have hi := (inside.2 j lt u seen).2.1
    rw [LayerTables.prefix_length,pc] at hi
    omega
  rw [← Nat.add_sub_of_le le,run_add,ret,PMF.pure_bind] at seen
  exact ⟨le,seen⟩

/-- Physical contract at the original rank. The price is the sum of
`LayerTables.prefixFee` at entry and `ForestSwitch.price` at PC + 760
with the actual length of P. The output value is the unmodified raw list.
The bound on 113 adds the shared allocation, the root reservation and
the selected per-tree allowance to f. -/
theorem release (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ B.col)
    (h : Input B t q d a f g ch G C s)
    (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    let T := price hd h P
    let ans := law hd B t q a C
    let ptr := base B q C f
    let E := changes f ptr
    ∃ w k z, Prefix hd h w k z ∧
      Runs w prefixText s.mem k E
        (fun v => v = z.mem ∧ v 113 = (ptr:ℤ) ∧ v 146 = (ptr:ℤ) ∧
          v 150 = (C.length:ℤ) ∧ Guest.Clean ptr v) ∧
      Steps w prefixText s.mem z.mem k ∧ PrefixIn prefixText s.mem k E ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s k E ∧ run P k s = PMF.pure z ∧
      z.pc = s.pc+760 ∧ z.halted = false ∧ Guest.Placed P z.pc (ForestSwitch.program true z.pc) ∧
      T = prefixPrice (h.context hd) t g ch s.pc + switchPrice hd h P z.pc ∧
      ∃ ν μ, Stage P z (switchPrice hd h P z.pc) ans (Output hd B t q a f C s) ν ∧
        μ = ν.map (Exit.after k) ∧ Stage P s T ans (Output hd B t q a f C s) μ ∧
        μ.map (fun y => AppendRoots.readback n y.state.mem) = ans ∧
        (∀ N ≥ T, run P N s = μ.bind (fun y => run P (N-y.ticks) y.state)) ∧
        ∀ y ∈ μ.support,
          let v := y.state
          k ≤ y.ticks ∧ y.ticks ≤ T ∧ v ∈ (run P (y.ticks-k) z).support ∧
          v.pc = s.pc+4078 ∧ v.halted = false ∧ v.time ≤ s.time+T ∧
          v.peak ≤ max s.peak (space s.mem) + 2*T ∧
          space v.mem ≤ max s.peak (space s.mem) + 2*T ∧
          AppendRoots.Controller ptr 0 y.value v.mem ∧
          AppendRoots.readback n v.mem = y.value ∧
          v.mem 117 = (y.value.length:ℤ) ∧ v.mem 118 = (ptr:ℤ) ∧ v.mem 119 = 0 ∧
          0 ≤ v.mem 113 ∧ Guest.Clean (v.mem 113).toNat v.mem ∧
          ptr + slots n d a * n ≤ (v.mem 113).toNat ∧
          (v.mem 113).toNat ≤ f + extra hd B t q a C ∧
          v.mem 148 = s.mem 148 ∧ (∀ i, 257 ≤ i → i < f → v.mem i = s.mem i) ∧
          SameOutside (changes f (v.mem 113).toNat) s.mem v.mem ∧
          GramRAM.Packed v.mem g (GramScale.columns B t) (GramScale.rhs B t) ∧
          CacheRAM.Materialized G (LevelReuse.prepare B t) v.mem ∧ Edge.TableAt v.mem ch C.get := by
  intro T ans ptr E
  obtain ⟨w,k,z,r⟩ := prefix_uniform hn hd full h
  obtain ⟨ret,pc,on,tail,stores,_⟩ := r.placed site
  obtain ⟨ν,sw,st,_,read⟩ := r.coupled hn full site
  refine ⟨w,k,z,r,r.library,r.path.steps,r.path.writes,r.path.frame,stores,ret,pc,on,tail,
    r.price_eq P,ν,_,sw,rfl,st,read,st.segment.resume,?_⟩
  intro y hy v
  have out := (st.post y hy).1
  obtain ⟨ticks,seen,time,peak,mem⟩ := resources st y hy
  obtain ⟨le,after⟩ := r.traversed site seen out.pc
  exact ⟨le,ticks,after,out.pc,out.live,time,peak,mem,out.control,out.read,out.control.stored,
    out.control.ptr,out.control.remaining,(Int.natCast_nonneg _).trans_eq out.free.symm,out.clean,
    out.low,out.top,out.saved,out.prior,out.frame h.clean,out.resident h⟩

/-- Original-rank equality in terms of values alone. No execution,
support, index, dimension cast, positivity or reduction premise is needed
beyond space for the requested split. -/
theorem original_list (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a : ℕ) :
    (RecPlan.build RecPlan.fair n (6+Regime.logarithm n) B t q).bind (law hd B t q a) =
      GeneralForest.run RecPlan.fair d B t q a (ForestInput.count n 4) 6 :=
  bind_eq hd B t q a

-- Fixed machine images and executable transports.
#print axioms LayerTables.original
#print axioms prefixText
#print axioms ForestSwitch.program
#print axioms ForestArgs.listArgs
#print axioms GeneralForest.run
#print axioms atSplit
#print axioms basis
#print axioms columns
#print axioms rhs
#print axioms cut
#print axioms cached
#print axioms child
#print axioms roots
#print axioms extra
#print axioms AppendRoots.readback

-- Entry, deterministic path, placed return, equality and composition.
#print axioms Input.feed
#print axioms Input.context
#print axioms Input.wired
#print axioms Prefix.library
#print axioms Prefix.placed
#print axioms Prefix.coupled
#print axioms Prefix.traversed
#print axioms placed
#print axioms release
#print axioms original_list
#print axioms spine_eq
#print axioms list_eq
#print axioms compose_le
#print axioms compose
#print axioms relocated
#print axioms Boundary.both
#print axioms Boundary.zero_cut
end CVPRelease.OriginalCast
