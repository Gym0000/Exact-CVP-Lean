import ExactCVP.ReleaseColdCache
import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialAggregate
import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseRoundStartExample
import ExactCVP.ReleaseRoundStartRead

/-!
# Paid start of the chronological CVP round

`program pc` is the coin-free 247-instruction fragment after the table.
It builds one canonical chart, resets the link at 257, then installs the
four scorer arguments. The live RAM, including all old filter and table
words, is the source for the following round.

* `release` gives one execution at an arbitrary site. Its price and width
  bounds are uniform in the original wire length and rank.
* `from_positions` and `at_trials` locate the two consecutive fragments
  and the following instruction in the installed image.
* `Resident.table` is the cursor-independent table on actual RAM.
  `Resident.scan` gives validity and dispatch at every live offset.
  `Resident.result` recovers the original result via `tableView`, which
  reads the former end from 226. `Resident.incompatible` proves why the
  original cursor clause cannot hold on the advanced memory itself.
* `Ready.start` and `Ready.round_law` support any suitable future budget.
  `handoff` applies the existing implementation directly to the live source.
* `quantitative` is conditional on the remaining consumer. The specialization
  `quantitative_calls` requires only the two branch contracts and budgets.
-/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open ColdCache (chart)
open LargeGate (Main)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {ρ δ : ℝ}

theorem Ready.main (h : Ready c A t x us z) (regime : Regime.main c n = true) :
    z.mem 249 = 1 := by
  obtain ⟨_,_,_,_,_,orig,_⟩ := h.previous
  rw [orig.header.flags.bank.main,regime]
  rfl

/-- The exact cache entry, physical zero store and final transfer all
occur in the same run. Register 257 is unrestricted up to the store. -/
theorem Transition.events (e : Transition P c A t x us s z) :
    (∀ i ≤ ticks m n, ∀ y ∈ (run P i s).support,
      y.pc = s.pc+64 ↔ i = ColdCache.packTicks m n+10) ∧
    (∀ y ∈ (run P (ColdCache.ticks m n+2) s).support,
      Chunks.indirect y.mem P[y.pc]? = some (.write 257 0)) ∧
    ∃ a b, run P (ColdCache.ticks m n) s = PMF.pure a ∧
      a.pc = s.pc+239 ∧ a.mem 257 = s.mem 257 ∧ run P 3 a = PMF.pure b ∧
      b.pc = s.pc+242 ∧ b.mem 257 = 0 ∧ run P 5 b = PMF.pure z ∧
      z.mem 165 = s.mem 241 ∧ z.mem 166 = s.mem 240 ∧
      z.mem 167 = s.mem 221 ∧ z.mem 168 = s.mem 222 := by
  obtain ⟨a,b,path⟩ := e.physical
  have high := path.input.high
  have root : b.pc = a.pc+3 := path.root.next
  exact ⟨fun _ hi _ hy => path.once hi hy,fun _ hy => path.root_store hy,a,b,
    path.cache.deterministic,path.cache.next,path.cache.result.high _ le_rfl (by omega),
    path.root.run_eq,by rw [root,path.cache.next],path.zero,path.copy.run_eq,e.output.bank⟩

/-- The RAM certificate, return state and public bounds refer to the
same deterministic path. Every word of the former table is still live. -/
theorem release (fit : Fits c ρ δ) (full : LinearIndependent ℚ A.col)
    (regime : Regime.main c n = true) (r : TrialTable.Ready c A t x us s)
    (here : At P s.pc (program s.pc)) :
    let B := (replay A x n).basis
    let L := (cvpBits A t).length
    let f := (s.mem 212).toNat
    let W := ColdCache.window f m n (ColdCache.width B t s.mem)
    let E := writes f m n
    let k := ticks m n
    HasRate (price c s.pc) 0 ∧ HasRate (spacePrice c s.pc) 0 ∧
    HasRate (pointers c) 0 ∧ HasRate baseWidth 0 ∧
    ∃ z, Transition P c A t x us s z ∧
      Runs W text s.mem k E (fun v => v = z.mem ∧
        Output (s.mem 221).toNat (s.mem 222).toNat f B t s.mem v ∧
        Resident B c us (v 131).toNat v) ∧
      PrefixIn text s.mem k E ∧ SameOutside E s.mem z.mem ∧
      run P k s = PMF.pure z ∧ z.pc = s.pc + (program s.pc).length ∧
      z.halted = false ∧ WellFormed z ∧ z.mem 249 = 1 ∧
      z.mem 226 = s.mem 212 ∧ z.mem 227 = (chart f m n:ℤ) ∧
      z.mem 212 = (ColdCache.finish f m n:ℤ) ∧ Guest.Clean (z.mem 212).toNat z.mem ∧
      GramRAM.Packed z.mem f (GramScale.columns B t) (GramScale.rhs B t) ∧
      CacheRAM.Materialized (chart f m n) (LevelReuse.prepare B t) z.mem ∧
      CacheRAM.Stores P s k (chart f m n) n z.mem ∧
      z.mem 257 = 0 ∧ TurnWinner.Data (z.mem 212).toNat (scoreWidth n L)
        (z.mem 221).toNat (z.mem 222).toNat B t z.mem ∧
      (∀ i, RoundImage.fixed i → ¬ (165 ≤ i ∧ i ≤ 168) → i ≠ 226 → i ≠ 227 →
        z.mem i = s.mem i) ∧
      (∀ i, 265 ≤ i → i < f → z.mem i = s.mem i) ∧
      z.mem 150 = s.mem 150 ∧ z.mem 151 = s.mem 151 ∧ TurnTable.read z.mem = TurnTable.read s.mem ∧
      DenomRAM.Billed P s z k ∧ z.time ≤ s.time + price c s.pc n L ∧
      TapeRAM.PrefixSafe P s k (price c s.pc n L) E ∧
      (z.mem 226).toNat.size ≤ pointers c n L ∧ (z.mem 227).toNat.size ≤ pointers c n L ∧
      (z.mem 212).toNat.size ≤ pointers c n L ∧
      (∀ Z T, TrialTable.walk B t z.mem c Z T = TrialTable.walk B t s.mem c Z T) ∧
      ∀ fuel, run P (k+fuel) s = run P fuel z := by
  intro B L f W E k
  obtain ⟨z,e⟩ := execute full r here
  obtain ⟨_,_,path⟩ := e.physical
  have out := e.output
  have post := e.post
  obtain ⟨l,h,_⟩ := post.fresh_sizes
  obtain ⟨base,num⟩ := out.toFrame.descriptors
  have mem : z ∈ (run P (ticks m n) s).support := by rw [path.deterministic]; simp
  exact ⟨rate fit _,space_rate fit _,pointers_rate fit,baseWidth_rate,z,e,
    path.exactPath.runs ⟨rfl,out,post.resident⟩,path.exactPath.writes,path.exactPath.frame,
    path.deterministic,by rw [length]; exact e.pc,post.live,post.well,post.main regime,
    out.cols.trans out.before.symm,out.cachePtr,out.cursor,post.clean,out.packed,out.cache,path.stores,
    post.root,post.scorer,out.toFrame.fixed,fun i hi lt => out.high i (by omega) lt,
    base,num,(e.table_at le_rfl mem).2.2.1,path.billed,e.path.time,path.safe e.path.time,
    l,h,post.bound,e.law,path.resume⟩

/-- In the installed image the new entry point supports any future
allocation fees with at least one row for the fallback. No assumption
about branch code is needed to reach it or to establish the round law. -/
theorem at_trials (body : Main) (S Z : Program) (full : LinearIndependent ℚ A.col)
    (r : TrialTable.Ready c A t x us s) (pc : s.pc = TrialTable.start S) :
    let H := compile body c S Z
    let L := (cvpBits A t).length
    ∃ z, Transition H c A t x us s z ∧
      run H (ticks m n) s = PMF.pure z ∧ z.pc = start S ∧
      Guest.Placed H z.pc (body c S Z z.pc) ∧
      ∀ T growth, n ≤ TrialFold.Fees.fallback growth →
        let model := core c A t x z Z T (baseWidth n L) (capacity z.mem growth) growth
        RoundImage.Start model z.pc z ∧ model.source = z.mem ∧
        RoundImage.law model = TrialTable.walk (replay A x n).basis t s.mem c Z T := by
  intro H L
  obtain ⟨z,e,_,loc,site,_⟩ := installed body S Z full r pc
  obtain ⟨_,_,path⟩ := e.physical
  exact ⟨z,e,path.deterministic,loc,site,fun T g hg =>
    ⟨e.post.start_at_capacity full Z T g hg,rfl,e.post.round_law r Z T _ _ _⟩⟩

#print axioms links
#print axioms text
#print axioms program
#print axioms route
#print axioms compile
#print axioms body
#print axioms clean
#print axioms length
#print axioms image
#print axioms entry
#print axioms Stages.certificate
#print axioms Stages.stores
#print axioms Resident.result
#print axioms Resident.incompatible
#print axioms Resident.read_eq
#print axioms Resident.stored
#print axioms Resident.scan
#print axioms Ready.frontier
#print axioms Transition.events
#print axioms Transition.table_at
#print axioms Transition.prefix_at
#print axioms Ready.observed_law
#print axioms Ready.start
#print axioms execute
#print axioms release
#print axioms from_positions
#print axioms at_trials
#print axioms handoff
#print axioms needed
#print axioms quantitative
#print axioms quantitative_calls
#print axioms reduction
#print axioms Boundary.empty
#print axioms Boundary.relocated
end CVPRelease.RoundStart
