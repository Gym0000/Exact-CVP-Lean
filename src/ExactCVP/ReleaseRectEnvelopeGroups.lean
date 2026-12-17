import ExactCVP.ReleaseRectEnvelopeRate

/-!
# Cursor accounting with interleaved slice and deduplication allocations

This specialization also allows the caller to allocate the full slice
and the two independent deduplication outputs afresh at each visit.
The extra space is accounted for before taking the address width.
The time charge here still starts at the entry to RectSetup.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits)
open LinftySVP.Algorithm (Program State WellFormed)
open WalkFinish (sum_size product_size)
open LinkRate (const_rate rank_rate scale_rate)
open Twice (Pair prepare selectPairs)
open Spec (Basis Coeff)
open RectSetup (Bank Raw rectangle)

variable {n m q g w P U K base Q F r d f j target : ℕ} {c : Schedule}
  {p : Bank} {H Z : Program} {s z z' : State} {T : ℕ → ℕ} {ρ δ : ℝ}
  {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {raw : List (Pair n)} {ys : List (Coeff n)}
  {X : Split.IntTable q n} {ids : LabelMaterial.Pairs r q} {h key : Coeff n}

/-- Space for up to one two-projection slice and its two deduplications. -/
def groupSpace (c : Schedule) (n m : ℕ) := Meter.limit c n * (4*m + 12)

/-- An address used in the proof only. It adds the maximum aggregate
preparation space to the initial frontier, once for the whole run. -/
def groupBase (c : Schedule) (n m base : ℕ) := base + Meter.limit c n * groupSpace c n m

def groupBits (n m U : ℕ) := U + 2*(n+10) + m + 6

theorem groupBase_size (start : base.size ≤ U) (c : Schedule) (n m : ℕ) :
    (groupBase c n m base).size ≤ groupBits n m U := by
  let L := Meter.limit c n
  have len : L.size ≤ n+10 := count_size c n
  have s : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : (4*m).size ≤ 3 + m.size := product_size 4 m
  have b : (4*m+12).size ≤ max (4*m).size 4 + 1 := sum_size (4*m) 12
  have e := product_size L (4*m + 12)
  have d := product_size L (L*(4*m + 12))
  change (base + L*(L*(4*m + 12))).size ≤ _
  unfold groupBits
  exact (sum_size ..).trans (by omega)

theorem group_unit_rate (c : Schedule) (K : ℕ) (Z : Program) {M G W P U : Cost}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate P 0) (hu : HasRate U 0) :
    HasRate (fun n l => Unit c K Z n (M n l) (G n l) (W n l) (P n l)
      (groupBits n (M n l) (U n l))) 0 :=
  unit_rate c K Z hm hg hw hp
    (((hu.add (scale_rate 2 (rank_rate.add (const_rate 10)))).add hm).add (const_rate 6))

/-- The number of records is the length of the actual filtered stream.
Word 234 survives the physical debit. Its growth bound uses the length
of that stream before either deduplication, allowing an entire raw slice. -/
theorem group_pointer
    (group : DualDedup.Group f (prepare A t t₁ t₂) X h ids (selectPairs raw key) z.mem)
    (test : GroupCredit.Out c target Q d z z') (pairs : raw.length ≤ Meter.limit c n)
    (lo : F ≤ f) (slice : f ≤ F + GroupBuild.sliceSpace raw.length m) :
    z'.mem 234 = (DualDedup.finish f r m : ℤ) ∧
    F ≤ (z'.mem 234).toNat ∧ (z'.mem 234).toNat ≤ F + groupSpace c n m := by
  have ptr := (test.frame 234 (by rw [Debit.mem_footprint]; decide)).trans group.physical.next
  have count : r ≤ raw.length := by
    have eq := congrArg List.length group.stream
    rw [DedupPayload.group, List.length_ofFn] at eq
    rw [eq]
    exact List.length_filter_le ..
  have advance : DualDedup.finish f r m ≤
      F + GroupBuild.sliceSpace (Meter.limit c n) m +
        10 * Meter.limit c n + 2 * (Meter.limit c n * m) := by
    have step : f ≤ F + GroupBuild.sliceSpace (Meter.limit c n) m :=
      slice.trans (by unfold GroupBuild.sliceSpace; gcongr)
    have lim := count.trans pairs
    rw [DualDedup.finish_eq]
    gcongr
  refine ⟨ptr, ?_⟩
  rw [ptr, Int.toNat_natCast]
  constructor
  · rw [DualDedup.finish_eq]
    omega
  · exact advance.trans_eq (by unfold GroupBuild.sliceSpace groupSpace; ring)

/-- The balance indexes a bound before allocating the next group. -/
structure GroupCursor (c : Schedule) (n m g w U base Q F : ℕ) : Prop where
  start : base.size ≤ U
  credit : Q ≤ Meter.limit c n
  bound : F ≤ base + (Meter.limit c n - Q) * (groupSpace c n m + capacity c n m g w)

theorem GroupCursor.initial (start : base.size ≤ U) (credit : Q ≤ Meter.limit c n) :
    GroupCursor c n m g w U base Q base :=
  ⟨start, credit, Nat.le_add_right ..⟩

theorem GroupCursor.before (cur : GroupCursor c n m g w U base Q F) (pos : 0 < Q)
    (step : f ≤ F + groupSpace c n m) :
    Cursor c n m g w (groupBits n m U) (groupBase c n m base) Q f := by
  have extra := Nat.mul_le_mul_right (groupSpace c n m)
    (Nat.sub_lt (pos.trans_le cur.credit) pos)
  rw [Nat.succ_mul] at extra
  have prev := cur.bound
  rw [Nat.mul_add] at prev
  refine ⟨groupBase_size cur.start c n m, cur.credit, ?_⟩
  unfold groupBase
  omega

theorem GroupCursor.advance (cur : GroupCursor c n m g w U base Q F)
    (pos : 0 < d) (ok : d ≤ Q) (prep : f ≤ F + groupSpace c n m)
    (step : j ≤ f + capacity c n m g w) : GroupCursor c n m g w U base (Q-d) j := by
  have := cur.credit
  have le : Meter.limit c n - Q + 1 ≤ Meter.limit c n - (Q-d) := by omega
  have room := Nat.mul_le_mul_right (groupSpace c n m + capacity c n m g w) le
  rw [Nat.succ_mul] at room
  have := cur.bound
  exact ⟨cur.start, by omega, by omega⟩

theorem GroupCursor.bits (cur : GroupCursor c n m g w U base Q F) :
    F.size ≤ cursorBits c n m g w (groupBits n m U) := by
  apply cursor_le (groupBase_size cur.start c n m)
  have room := Nat.mul_le_mul_right (groupSpace c n m + capacity c n m g w)
    (Nat.sub_le (Meter.limit c n) Q)
  rw [Nat.mul_add (Meter.limit c n)] at room
  unfold groupBase
  have := cur.bound
  omega

/-- The accepted call reads the actual allocation frontier of the
producer. The new invariant is indexed by the actual residual credit
and the returned clean address. It can be used again at the next key. -/
theorem group_visit (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ i : ℕ, 2 ≤ i → (T i : ℝ) ≤ K * (i : ℝ) ^ (3 - δ))
    (group : DualDedup.Group f (prepare A t t₁ t₂) X h ids (selectPairs raw key) z.mem)
    (test : GroupCredit.Out c target Q (OnlineLimit.debit A t t₁ t₂ c h ys.length raw key) z z')
    (flag : z'.mem 136 = 1) (mem : key ∈ TileRows.chosen raw) (hy : 0 < ys.length)
    (gate : q + ys.length + raw.length ≤ Meter.limit c n)
    (bounds : GroupBuild.Bounds w (prepare A t t₁ t₂) X ys.get h)
    (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z)) (site : s.pc.size ≤ P)
    (cur : GroupCursor c n m w w U base Q F)
    (lo : F ≤ f) (slice : f ≤ F + GroupBuild.sliceSpace raw.length m)
    (reserve : p.free = (z'.mem 234).toNat + 66) :
    let L := prepare A t t₁ t₂
    let rows := rectangle L h (selectPairs raw key) ys (occupied mem) hy
    let U' := groupBits n m U
    let base' := groupBase c n m base
    let ptr := (z'.mem 234).toNat
    Raw p L group.arrays rows h s.mem →
      ∃ μ, Paid H Z T c K w w P U' base' Q ptr p L group.arrays rows h s μ ∧
        FlagImage.Stage H s ((z'.mem 137).toNat * (2 * Unit c K Z n m w w P U'))
          (DenseCoeff.keyLaw A t t₁ t₂ h ys Z T raw key)
          (Post c w w P U' K base' Q ptr Z p L group.arrays rows h s) (μ.map reply) ∧
        ∀ y ∈ μ.support,
          let next := (y.state.mem 111).toNat
          F ≤ next ∧ next ≤ F + groupSpace c n m + capacity c n m w w ∧
          Guest.Clean next y.state.mem ∧ GroupCursor c n m w w U base (z'.mem 135).toNat next := by
  intro L rows U' base' ptr input
  obtain ⟨ok, _, credit, _⟩ := accepted test flag
  obtain ⟨_, low, high⟩ := group_pointer group test (by omega) lo slice
  have pos : 0 < OnlineLimit.debit A t t₁ t₂ c h ys.length raw key :=
    debit_pos c n rows.hu rows.hv rows.hw
  have entry := cur.before (pos.trans_le ok) high
  obtain ⟨μ, paid, stage⟩ := after_credit fit calls rate group test flag mem hy gate bounds
    live well here site entry reserve input
  refine ⟨μ, paid, stage, ?_⟩
  intro y hy
  obtain ⟨next, eq, order, answer, step, clean, _, _⟩ := (paid.all y hy).tail
  simp only [eq, credit, Int.toNat_natCast]
  exact ⟨low.trans (order.trans ((Nat.le_add_right ..).trans answer)),
    step.trans (Nat.add_le_add_right high _), clean, cur.advance pos ok high step⟩

/-- The first two inequalities allow allocation by the caller between
successive visits. They follow from `group_pointer` for the actual group
layout. The remaining inequalities cover the reservation before entry. -/
inductive GroupChain : ℕ → List (Visit H Z T c K n m g w P) → ℕ → Prop
  | nil (F : ℕ) : GroupChain F [] F
  | cons {F f last : ℕ} {x : Visit H Z T c K n m g w P} {xs}
      (low : F ≤ f) (prep : f ≤ F + groupSpace c n m)
      (lo : f ≤ x.p.free) (reserve : x.p.free ≤ f + 66)
      (tail : GroupChain x.next xs last) : GroupChain F (x::xs) last

/-- Iteration with fresh group allocations, valid at every prefix and
with a common bit bound that also applies after the last debit. -/
theorem iterate_groups {xs : List (Visit H Z T c K n m g w P)} {last : ℕ}
    (cur : GroupCursor c n m g w U base Q F) (path : GroupChain F xs last)
    (ok : spent xs ≤ Q) :
    (∀ x ∈ xs, x.Within (groupBits n m U)) ∧
    (xs.map Visit.bill).sum ≤ spent xs * (2 * Unit c K Z n m g w P (groupBits n m U)) ∧
    F ≤ last ∧ last ≤ F + xs.length * (groupSpace c n m + capacity c n m g w) ∧
    GroupCursor c n m g w U base (Q - spent xs) last ∧
    last.size ≤ cursorBits c n m g w (groupBits n m U) := by
  induction path generalizing Q with
  | nil =>
    refine ⟨by simp, by simp [spent], le_rfl, by simp, ?_, cur.bits⟩
    simpa only [spent, List.map_nil, List.sum_nil, Nat.sub_zero] using cur
  | @cons F f last x xs low prep lo reserve _ ih =>
    rw [spent_cons] at ok
    have head : x.amount ≤ Q := by omega
    have entry := cur.before (x.positive.trans_le head) prep
    obtain ⟨hx, step, _⟩ := x.step entry lo reserve head
    have next := cur.advance x.positive head prep step
    obtain ⟨all, cost, prev, bound, done, bits⟩ := ih next (by omega)
    refine ⟨List.forall_mem_cons.mpr ⟨hx, all⟩, ?_, ?_, ?_, ?_, bits⟩
    · rw [List.map_cons, List.sum_cons, spent_cons, Nat.add_mul]
      exact Nat.add_le_add (hx.limit.trans (price_le x.positive K Z m g w P _)) cost
    · exact low.trans (lo.trans ((Nat.le_add_right ..).trans (hx.low.trans prev)))
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [spent_cons, ← Nat.sub_sub]
      exact done

#print axioms groupSpace
#print axioms groupBase
#print axioms groupBits
#print axioms groupBase_size
#print axioms group_unit_rate
#print axioms group_pointer
#print axioms GroupCursor.initial
#print axioms GroupCursor.before
#print axioms GroupCursor.advance
#print axioms GroupCursor.bits
#print axioms group_visit
#print axioms iterate_groups

end CVPRelease.RectEnvelope
