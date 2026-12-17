import ExactCVP.ReleaseGroupLoadPlaced

/-! # Projecting the reusable high arrays from the build result -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open GroupSlice (records)
open GroupBuild (plan groups)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {x : GroupBuild.Sources} {l : GroupBuild.Plan} {y : ℕ} {Y : IntTable y n}
  {ids : Pairs r u}

/-- Forget all of the producer-only pointers. -/
def ofPlan (l : GroupBuild.Plan) : Bases :=
  ⟨l.sorted, l.desc, l.left.ids, l.left.mid, l.left.delta, l.next⟩

/-- Reindex the very same occurrence pairs, with no inverse lookup in A. -/
def reindex (A : IntTable u n) (ids : Pairs r u) : Pairs (records A ids).length u :=
  ids ∘ Fin.cast (GroupSlice.records_length A ids)

theorem build_space (space : GroupBuild.Space x u r y m n) (le : g ≤ r) :
    Space (ofPlan (plan x r y m n)) r g m := by
  have := space.start
  have := space.ids.high
  have := space.ids.bound
  constructor <;> constructor <;> simp only [ofPlan, plan] <;> omega

theorem from_built_for (built : GroupBuild.Built l C A Y h ids s)
    (space : Space (ofPlan l) r (groups A ids) m)
    (eq : records A ids = raw) (len : raw.length = r) :
    High (ofPlan l) raw C A h (ids ∘ Fin.cast len) s := by
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  unfold groups at space
  rw [eq] at space
  have hand := GroupSlice.common_handoff built.material built.order rep
  exact of_handoff space rep hand built.material.mid built.material.delta
    built.material.material.input.pairs

/-- This implication uses the producer's return registers only at its
original return. High.transport can move the conclusion to any later state. -/
theorem from_built (built : GroupBuild.Built l C A Y h ids s)
    (space : Space (ofPlan l) r (groups A ids) m) :
    High (ofPlan l) (records A ids) C A h (reindex A ids) s :=
  from_built_for built space rfl (GroupSlice.records_length ..)

theorem from_build (space : GroupBuild.Space x u r y m n)
    (built : GroupBuild.Result x C A Y h ids v s) :
    High (ofPlan (plan x r y m n)) (records A ids) C A h (reindex A ids) s :=
  from_built built.toBuilt (build_space space (GroupBuild.groups_le ..))

/-- Even a complete change of the producer's scratch convention is harmless
once its five regions have been retained. -/
theorem from_build_later (space : GroupBuild.Space x u r y m n)
    (built : GroupBuild.Result x C A Y h ids v s)
    (same : ∀ i, 256 < i → i < (plan x r y m n).next → z i = s i)
    (bank : Bank (ofPlan (plan x r y m n)) r m j z) :
    Entry (ofPlan (plan x r y m n)) j (records A ids) C A h (reindex A ids) z :=
  (from_build space built).reenter same (by rw [GroupSlice.records_length]; exact bank)

/-- The supplied coefficient table is still resident at this visit,
even though its old low pointer is no longer needed. -/
theorem lookup {base : ℕ} (o : Visit W b j raw d C A h p s z k)
    (below : Before b.F base (u*n)) (data : TableAt s base A) :
    let ps := selectPairs raw d
    (∀ i : Fin (keepRows (C.midRow h) ps).length,
      RecoverRows.PairAt z base u n ((z 237).toNat+i.val*2) ((keepRows (C.midRow h) ps).get i)) ∧
    (∀ i : Fin (keepRows C.diffRow ps).length,
      RecoverRows.PairAt z base u n ((z 221).toNat+i.val*2) ((keepRows C.diffRow ps).get i)) := by
  have coef := DualDedup.before_table below o.saved.prior data
  simp only [o.group.physical.w.ids, o.group.physical.z.ids, Int.toNat_natCast]
  exact ⟨o.group.mid.lookupAt coef, o.group.delta.lookupAt coef⟩

#print axioms ofPlan
#print axioms reindex
#print axioms build_space
#print axioms from_built
#print axioms from_build
#print axioms from_build_later
#print axioms lookup

end CVPRelease.GroupLoad
