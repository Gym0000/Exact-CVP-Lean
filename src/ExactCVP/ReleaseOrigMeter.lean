import ExactCVP.ReleaseListRoot
import ExactCVP.ReleaseOriginalCast
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseOrigMeterGrid
import ExactCVP.ReleaseOrigMeterPlaced
import ExactCVP.ReleaseOrigMeterTests

/-!
# Pricing the original list forest

* `extra_le` uses only the dimensions, the chosen depth and the tape bound
  for a positive child count. `extra_of_fields` derives the tape bound.
  `reservation` relates it to the actual repeated loop at every frontier.
* `Fields` measures the signed packed columns, target, common denominator,
  dimensions and both literal seed words. `ChildFields` concerns the signed
  entries of supported children. `replay_fields` supplies both on the grid.
* `release` takes a single unit estimate at the actual switch ports.
  `rootBudget` expresses those ports using only the original dimensions.
  `rootBudget_of_rule` also supplies the inputs to a pricing rule.
* `work_rate`, `work_site_rate`, `reserve_rate` and `allowance_rate`
  keep the two counts separate. `prefix_rate` retains the full cut saving.
* `placed_prefix` handles arbitrary destination contents and gives the
  exact cost trace. `generate` plugs the result into the placed list trial.

Compile the suffixes Space, Fields, Prefix, Ports, Budget, Rate, Grid,
Placed, Fixture and Tests in that order, then this file.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (State Program run space)
open LinftySVP.Algorithm.Structured (SameOutside)
open RootReturn (Data)
open ListSpine (Entry children law variance pick ceiling RootBudget)
open OriginalCast (widen basis child cut request slots extra)
open ForestLoop (Batch)
open SpineBudget (rowLimit listVolume)
open FlagImage (Stage)

variable {m n H g G grow unit w f b U : ℕ} {D : Data m n} {C : children D}
  {s : State} {P : Program} {hd : 15*D.d ≤ n}

/-- At the actual post-chart request the child keeps its physical width,
multiplicity and words. Subtracting the incoming frontier gives the same
increment for every placement, even across a binary carry. -/
theorem reservation (ok : Allowed D) (mem : C ∈ (law D).support)
    (hm : m ≤ b) (hn : n ≤ b) (level : SpineLaw.depth n (pick D).index ≤ b)
    (tape : Tape hd C b) (ctx : Context hd f G C) :
    let e := widen hd
    let xs := child e D.A (variance D) C
    let x := request ctx
    let t := Batch.fromArgs x
    let step := ForestSwitch.step x (basis e D.A) D.t (variance D) xs
    t.n = n ∧ t.n - cut e D.A (variance D) = SpineLaw.rank D.A (variance D) ∧
    xs.length = C.length ∧ ForestArgs.rowWords xs = ForestArgs.rowWords C ∧
    C.length ≤ rowLimit n D.d ∧
    t.slots = slots n D.d D.a ∧ t.slots ≤ listVolume n D.d D.a ∧
    t.count = ForestInput.count n 4 ∧ t.count ≤ listVolume n D.d D.a ∧
    (t.k+t.cap+1)*t.count = listVolume n D.d D.a ∧
    t.last step - f = extra hd D.A D.t (variance D) D.a C ∧
    t.last step ≤ f + (rowLimit n D.d + listVolume n D.d D.a + 1) *
      (8*(b*b) + 16*b + 29) := by
  intro e xs x t step
  have last : t.last step = f + extra hd D.A D.t (variance D) D.a C :=
    OriginalCast.last_eq ctx D.t
  have limit := extra_le hd ok mem hm hn level tape
  rw [reserve_eq] at limit
  exact ⟨e,OriginalCast.residual e D.A (variance D),OriginalCast.child_length e C,
    OriginalCast.child_words e C,supported_length ok mem,rfl,slots_le ..,rfl,count_le ..,rfl,
    by rw [last,Nat.add_sub_cancel_left],last.trans_le (Nat.add_le_add_left limit _)⟩

/-- Direct consumer with the sole external charge written at exactly the
ports, host length and label occurring in OriginalCast.charge. -/
theorem release (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (words : ChildFields D w)
    (tree : ∀ C ∈ (law D).support, ∀ f, H+14 ≤ f → f ≤ ceiling D H g G grow →
      ∀ ctx : Context h.split f G C,
        ForestSwitch.price (request ctx) (basis (widen h.split) D.A) D.t (variance D)
          (child (widen h.split) D.A (variance D) C) true (actualPorts ctx)
          P.length (s.pc+5459+760) ≤ SpineBudget.volume (request ctx) * U) :
    RootBudget h P grow
      (work n D.d D.a w (siteWidth H grow s.pc P.length) U)
      (allowance n D.d D.a w grow) := by
  apply rootBudget h ok data words
  intro C mem f lo hi
  let ctx := context h C lo
  exact (tree_iff ctx).mpr (tree C mem f lo hi ctx)

/-- Composition with the existing auxiliary contract. The returned
frontier is expressed relative to H. The program may be followed by any
continuation and the saved sparse peak need not be current. -/
theorem generate (move : AuxRequest.Positioned) (h : Entry D H g G s)
    (aux : ListSpine.Budget D H g G unit grow P s) (ok : Allowed D)
    (data : Fields D w) (words : ChildFields D w)
    (tree : TreeBound h.split H g G grow P.length s.pc U)
    (here : Guest.Placed P s.pc (ListSpine.roots s.pc)) :
    let T := ListSpine.price D H g G unit grow s.pc +
      work n D.d D.a w (siteWidth H grow s.pc P.length) U
    let E := allowance n D.d D.a w grow
    ∃ μ, Stage P s T (ListSpine.rawLaw D) (ListSpine.Rooted D H E s) μ ∧
      μ.map (fun e => AppendRoots.readback n e.state.mem) = ListSpine.rawLaw D ∧
      (∀ N ≥ T, run P N s = μ.bind (fun e => run P (N-e.ticks) e.state)) ∧
      ∀ e ∈ μ.support,
        let z := e.state
        let F := (z.mem 113).toNat
        e.ticks ≤ T ∧ z ∈ (run P e.ticks s).support ∧ z.pc = s.pc+9537 ∧
        z.halted = false ∧ z.time ≤ s.time+T ∧
        max z.peak (space z.mem) ≤ max s.peak (space s.mem) + 2*T ∧
        AppendRoots.readback n z.mem = e.value ∧ z.mem 117 = (e.value.length:ℤ) ∧
        H+14 ≤ F ∧ F ≤ H+E ∧ SameOutside (Finset.range 257 ∪ Finset.Ico H F) s.mem z.mem := by
  intro T E
  obtain ⟨μ,st,read⟩ := ListSpine.generate move h aux (rootBudget h ok data words tree) here
  refine ⟨μ,st,read,st.segment.resume,?_⟩
  intro e he z F
  have out := (st.post e he).1
  obtain ⟨_,endAt,limit,back⟩ := out.give
  obtain ⟨ticks,seen,time,peak,size⟩ := OriginalCast.resources st e he
  have endEq : F = endAt := by unfold F z; rw [back.free,Int.toNat_natCast]
  refine ⟨ticks,seen,out.pc,back.live,time,max_le peak size,back.read,back.count,
    back.high.trans_eq endEq.symm,endEq.trans_le limit,?_⟩
  intro i hi
  rw [Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at hi
  by_cases early : i < H
  · exact out.prior i (by omega) early
  exact (back.tail i (by omega)).trans (h.save.clean i (by omega)).symm

-- The executable texts and scalar evaluators.
#print axioms ListSpine.roots
#print axioms LayerTables.original
#print axioms ForestSwitch.program
#print axioms OriginalCast.prefixText
#print axioms LayerPrice.text
#print axioms OriginalCast.extra
#print axioms reader
#print axioms tables
#print axioms outputs
#print axioms forestArgs
#print axioms actualPorts
#print axioms reserve
#print axioms work
#print axioms allowance
#print axioms gridWidth

-- Specializations and consumers.
#print axioms reservation
#print axioms extra_of_fields
#print axioms prefix_bounds
#print axioms switch_inputs
#print axioms rootBudget
#print axioms rootBudget_of_rule
#print axioms rootBudget_grid
#print axioms placed_prefix
#print axioms release
#print axioms generate
#print axioms work_site_rate
#print axioms allowance_rate

end CVPRelease.OrigMeter
