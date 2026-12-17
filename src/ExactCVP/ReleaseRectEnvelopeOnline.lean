import ExactCVP.ReleaseRectEnvelopeHistory

/-!
# Specialization to an accepted key of the online group traversal

The statement uses the actual ordered fiber and both independent
deduplications. The physical value distribution is the one requested
by `OnlineLimit.engine`. An earlier accepted query is still charged
when a later balance test fails.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Fits)
open LinftySVP.Algorithm (Program State WellFormed)
open Spec (Basis Coeff)
open Twice (Pair prepare selectPairs keepRows)
open RectSetup (Bank Raw rectangle)
open CVPRelease.Flow (Exit)
open RecoverRows (Answer)
open FlagImage (Stage)

variable {n m a b v q g w P U K base Q F r target : ℕ} {c : Schedule}
  {p : Bank} {H Z : Program} {s z z' : State} {T : ℕ → ℕ} {ρ δ : ℝ}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h key : Coeff n} {ν : PMF (Exit (Answer a b v n))}
  {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {raw : List (Pair n)} {ys : List (Coeff n)}

/-- The projection used for composition with the coefficient loop. -/
noncomputable def reply (y : Exit (Answer a b v n)) : Exit (Option (Coeff n)) :=
  ⟨some y.value.2, y.state, y.ticks⟩

/-- In addition to the observable answer, keep the original rectangle
certificate so a continuation can use the pointer, frame, and header. -/
structure Post (c : Schedule) (g w P U K base Q F : ℕ) (Z : Program)
    (p : Bank) (C : Twice.Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Coeff n) (s : State)
    (ans : Option (Coeff n)) (u : State) : Prop where
  read : ans = some (RecoverRows.read p.decoder n u.mem)
  witness : ∃ y, y.state = u ∧ Returned c m g w U base Q F
    (price c K Z n m g w P U v a b) Z p C D R h s y

theorem Paid.stage (paid : Paid H Z T c K g w P U base Q F p C D R h s ν)
    {law : PMF (Option (Coeff n))}
    (observed : ν.map (fun y => some (RecoverRows.read p.decoder n y.state.mem)) = law) :
    Stage H s (debit c n v a b * (2 * Unit c K Z n m g w P U)) law
      (Post c g w P U K base Q F Z p C D R h s) (ν.map reply) := by
  refine SearchFork.weaken ?_ (price_le (debit_pos c n R.hu R.hv R.hw) K Z m g w P U)
  refine ⟨paid.physical.map (fun x => some x.2), ?_, ?_⟩
  · rw [PMF.map_comp, ← observed]
    exact Repeat.map_on fun y hy => congrArg some (paid.all y hy).result.read.symm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have out := paid.all y hy
    exact ⟨⟨congrArg some out.result.read.symm, y, rfl, out⟩, Nat.le_of_succ_le out.time⟩

theorem occupied (mem : key ∈ TileRows.chosen raw) : 0 < (selectPairs raw key).length := by
  obtain ⟨x, y, hxy, eq⟩ := TileRows.mem_chosen.mp mem
  exact List.length_pos_of_mem ((Twice.mem_selectPairs (p := (x,y))).mpr ⟨hxy,eq⟩)

/-- At the actual branch after `GroupCredit.join`, the price and updated
balance are known on the accepted path. -/
theorem accepted {amount : ℕ} (out : GroupCredit.Out c target Q amount z z')
    (flag : z'.mem 136 = 1) :
    amount ≤ Q ∧ z'.mem 137 = (amount : ℤ) ∧ z'.mem 135 = ((Q-amount : ℕ) : ℤ) ∧
      z'.pc = target := by
  have ok : amount ≤ Q := by
    by_contra no
    rw [out.flag, ite_eq_right no] at flag
    contradiction
  exact ⟨ok, out.price, by rw [out.credit, Debit.remaining, ite_eq_left ok],
    by rw [out.pc, ite_eq_left ok]⟩

/-- The accepted branch for a chosen key. The returned `Stage` has
the exact price form `cost key * unit` used by the online plan. -/
theorem execute_key (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (mem : key ∈ TileRows.chosen raw) (hy : 0 < ys.length)
    (pairs : raw.length ≤ Meter.limit c n) (other : ys.length ≤ Meter.limit c n)
    (source : q ≤ Meter.limit c n) (data : (prepare A t t₁ t₂).Bounded g)
    (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z)) (site : s.pc.size ≤ P)
    (cur : Cursor c n m g w U base Q F) (lo : F ≤ p.free) (reserve : p.free ≤ F+66)
    (ok : OnlineLimit.debit A t t₁ t₂ c h ys.length raw key ≤ Q) :
    let L := prepare A t t₁ t₂
    let ps := selectPairs raw key
    let rows := rectangle L h ps ys (occupied mem) hy
    ∀ {arrays : RecoverRows.Arrays n (keepRows (L.midRow h) ps).length
        (keepRows L.diffRow ps).length q},
      Raw p L arrays rows h s.mem → RecoverRows.Width arrays rows h w →
      ∃ μ, Paid H Z T c K g w P U base Q F p L arrays rows h s μ ∧
        Stage H s (OnlineLimit.debit A t t₁ t₂ c h ys.length raw key *
          (2 * Unit c K Z n m g w P U))
          (DenseCoeff.keyLaw A t t₁ t₂ h ys Z T raw key)
          (Post c g w P U K base Q F Z p L arrays rows h s) (μ.map reply) := by
  intro L ps rows arrays input words
  obtain ⟨μ, complete, law⟩ := RectSetup.execute_pairs fit calls rate A t t₁ t₂ h ps ys
    (occupied mem) hy live well here input
  have counts := group_counts A t t₁ t₂ h key pairs other source
  have paid := enclose complete counts data words site cur lo reserve ok
  exact ⟨μ, paid, paid.stage law⟩

/-- Specialization when the two lists of IDs are the ones produced by
the real dual deduplication. The setup bank is the caller's bank after
saving 66 words. Its ports and arrays are required only at call entry. -/
theorem after_credit {X : Split.IntTable q n} {ids : LabelMaterial.Pairs r q} {start : ℕ}
    (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (group : DualDedup.Group start (prepare A t t₁ t₂) X h ids (selectPairs raw key) z.mem)
    (test : GroupCredit.Out c target Q (OnlineLimit.debit A t t₁ t₂ c h ys.length raw key) z z')
    (flag : z'.mem 136 = 1)
    (mem : key ∈ TileRows.chosen raw) (hy : 0 < ys.length)
    (gate : q + ys.length + raw.length ≤ Meter.limit c n)
    (bounds : GroupBuild.Bounds w (prepare A t t₁ t₂) X ys.get h)
    (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z)) (site : s.pc.size ≤ P)
    (cur : Cursor c n m w w U base Q F) (reserve : p.free = F+66) :
    let L := prepare A t t₁ t₂
    let rows := rectangle L h (selectPairs raw key) ys (occupied mem) hy
    Raw p L group.arrays rows h s.mem →
      ∃ μ, Paid H Z T c K w w P U base Q F p L group.arrays rows h s μ ∧
        Stage H s ((z'.mem 137).toNat * (2 * Unit c K Z n m w w P U))
          (DenseCoeff.keyLaw A t t₁ t₂ h ys Z T raw key)
          (Post c w w P U K base Q F Z p L group.arrays rows h s) (μ.map reply) := by
  intro L rows input
  obtain ⟨ok, charge, _, _⟩ := accepted test flag
  rw [charge, Int.toNat_natCast]
  have inputs := from_group_bounds (D := group.arrays) (R := rows) bounds
  exact execute_key fit calls rate mem hy (by omega) (by omega) (q := q) (by omega)
    inputs.1 live well here site cur (by omega) reserve.le ok input inputs.2

#print axioms reply
#print axioms Paid.stage
#print axioms occupied
#print axioms accepted
#print axioms execute_key
#print axioms after_credit

end CVPRelease.RectEnvelope
