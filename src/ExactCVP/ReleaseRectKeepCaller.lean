import ExactCVP.ReleaseRectKeepObserve

/-!
# Continuing the chronological traversal

A caller may retain its two register choices for the cursor and best
pointer. The running balance is an arbitrary signed word. The descriptor
theorem transports the original stable occurrence IDs for every group,
including groups still to be visited.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open GroupBuild (Sources Plan Descriptor groups)
open GroupSlice (records)
open TileRows (chosen)
open RecoverRows (Region)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}
variable {v : Answer a b c n} {z : State} {r j k : ℕ}

/-- A held row can be read through the same low pointer after the search.
It is disjoint from the new candidate and ends before the new frontier. -/
theorem Result.held_row (e : Result Z p C D R h s v z)
    (reg : ℕ) (lo : 134 ≤ reg) (hi : reg < 200)
    (area : Region p.free (s.mem reg).toNat k) :
    z.mem reg = s.mem reg ∧
    Edge.rowView z.mem (z.mem reg).toNat k = Edge.rowView s.mem (s.mem reg).toNat k ∧
    (z.mem reg).toNat+k ≤ (z.mem 214).toNat ∧
    (z.mem 214).toNat+n ≤ (z.mem 111).toNat := by
  have bound := area.bound
  rw [e.bank reg lo hi]
  refine ⟨rfl, funext (fun i => e.old _ (area.cell i).1 (area.cell i).2),
    ?_, e.candidate.bounds⟩
  rw [e.answer, Int.toNat_natCast]
  omega

theorem Result.caller (e : Result Z p C D R h s v z) (cursor best : ℕ)
    (hc : 134 ≤ cursor ∧ cursor < 200) (hb : 134 ≤ best ∧ best < 200) :
    z.mem 135 = s.mem 135 ∧ z.mem cursor = s.mem cursor ∧ z.mem best = s.mem best ∧
    z.mem 257 = s.mem 257 ∧ Candidate n (coeffWidth D R h + 2) v.2 z.mem :=
  ⟨e.bank _ (by decide) (by decide), e.bank _ hc.1 hc.2, e.bank _ hb.1 hb.2, e.gap, e.candidate⟩

variable {G : Sources} {L : Plan} {ids : LabelMaterial.Pairs r q}
  {A : Split.IntTable q n} {l : ℕ} {is : List (Fin r)} {key : Spec.Coeff n}

theorem descriptor_keep (desc : Descriptor L A ids j l is key m)
    (held : ∀ i, (L.desc+2*j ≤ i ∧ i < L.desc+2*j+2) ∨
      (L.sorted ≤ i ∧ i < L.sorted+r) → u i = m i) :
    Descriptor L A ids j l is key u := by
  refine ⟨(held _ (.inl (by omega))).trans desc.start,
    (held _ (.inl (by omega))).trans desc.count, desc.positive, desc.bound, desc.strict, ?_,
    desc.payload, desc.decoded⟩
  apply Radix.ids_iff.mp
  intro i lt
  have bound := desc.bound
  exact (held _ (.inr (by omega))).trans (Radix.ids_iff.mpr desc.words i lt)

/-- This predicate uses the physical offsets, counts and streams, together
with their exact interpretations as source pairs in chronological order. -/
def Chronology (L : Plan) (A : Split.IntTable q n) (ids : LabelMaterial.Pairs r q)
    (m : Memory) : Prop :=
  ∀ j (hj : j < groups A ids), ∃ l is,
    Descriptor L A ids j l is ((chosen (records A ids))[j]'hj) m

theorem Result.chronology (e : Result Z p C D R h s v z)
    {hj : j < groups D.X ids}
    (selected : GroupBuild.Selected W G C D.X R.other h ids j hj m u)
    (high : 265 ≤ G.d) (room : (GroupBuild.plan G r c d n).next ≤ p.free)
    (prior : ∀ i, 265 ≤ i → i < (GroupBuild.plan G r c d n).next → s.mem i = u i) :
    Chronology (GroupBuild.plan G r c d n) D.X ids z.mem := by
  obtain ⟨b, _, _, _, _, built, _, taken⟩ := selected
  intro k hk
  obtain ⟨off, stream, desc⟩ := built.toBuilt.descriptor k hk
  refine ⟨off, stream, descriptor_keep desc ?_⟩
  intro i held
  have kr := hk.trans_le (GroupBuild.groups_le D.X ids)
  have bounds : 265 ≤ i ∧ i < (GroupBuild.plan G r c d n).next := by
    simp only [GroupBuild.plan] at held ⊢
    omega
  exact (e.old i bounds.1 (bounds.2.trans_le room)).trans
    ((prior _ bounds.1 bounds.2).trans (taken.prior _ (by omega) bounds.2))

/-- Adapter for the existing producer. The premises between group extraction
and this call are the resident results of the two representative passes. -/
theorem execute_group (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (high : RectSetup.High G) (g : GroupBuild.Space G q r c d n)
    {hj : j < groups D.X ids} (selected : GroupBuild.Selected W G C D.X R.other h ids j hj m u)
    (rep : RecoverRows.Represents D R)
    (old : ∀ i, 265 ≤ i → i < (GroupBuild.plan G r c d n).next → s.mem i = u i)
    (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    let loc := RectSetup.groupBank G r c d n a b
    Ports loc n a b c d s.mem → Guest.Clean loc.free s.mem →
    RecoverRows.IDs s.mem loc.mid D.mid → RecoverRows.IDs s.mem loc.diff D.diff →
    Edge.TableAt s.mem loc.x (R.wRows C h) → Edge.TableAt s.mem loc.y (R.zRows C) →
    ∃ ν, Complete H Z T plan K loc C D R h s ν ∧
      FlagImage.Stage H s (bill plan K Z s.pc loc C D R h (width s.mem))
        (law Z T C R h) (fun v z => Result Z loc C D R h s v z ∧
          Chronology (GroupBuild.plan G r c d n) D.X ids z.mem) ν := by
  intro loc ports clean left right xs ys
  have raw := RectSetup.from_group high g selected rep old ports clean left right xs ys
  obtain ⟨ν, e⟩ := execute fit calls rate raw live well site
  have start : 265 ≤ G.d := high.rows.trans ((Nat.le_add_right ..).trans g.rows.bound)
  have room : (GroupBuild.plan G r c d n).next ≤ loc.free := by
    simp only [loc, RectSetup.groupBank]
    omega
  refine ⟨ν, e, e.stage.segment, e.joint, ?_⟩
  intro y hy
  obtain ⟨out, paid⟩ := e.stage.post y hy
  exact ⟨⟨out, out.chronology selected start room old⟩, paid⟩

#print axioms Result.held_row
#print axioms Result.caller
#print axioms descriptor_keep
#print axioms Result.chronology
#print axioms execute_group

end CVPRelease.RectKeep

