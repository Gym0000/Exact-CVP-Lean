import ExactCVP.ReleaseListMeterMachine

/-!
# From signed inputs to one original-wire allowance

The four transmitted words can have common factors. A bound on the
reduced rationals alone would lose those factors. The layout also gives
a bound on the binary movement count because the rank is positive.
-/

namespace CVPRelease.ListMeter

open LinftySVP.Algorithm (bits State)
open CVP.Parameters (Cost HasRate)
open RootReturn (Data)
open Spec (Basis Coeff cvpBits)
open ListSpine (Entry variance)
open InputBounds (TableInput W)

variable {m n H g a pc grow b L : ℕ} {D : Data m n} {s : State}
    {A : Basis m n} {t : Fin m → ℚ} {q δ : ℚ}

/-- An unconditional identity for the price input of the real save.
The count comes from the very list whose rows start at D.moves. -/
theorem descriptor_sum (D : Data m n) :
    D.width = m.size + n.size + D.fields.size + D.matrix.size + D.target.size +
      D.moves.size + D.us.length.size + D.d.size + D.a.size + bits (D.x : ℤ) +
      bits (D.y : ℤ) + (CVPBase.Distance.denominator D.A D.t).size +
      bits D.b + bits D.q := by
  simp only [RootReturn.Data.width, RootReturn.Data.words, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Setup.bits_nat, Nat.add_zero, Nat.add_assoc]

/-- A scalar obtained directly from the original operands of any one call. -/
def inputWidth (D : Data m n) (H g a pc grow : ℕ) :=
  (cvpBits D.A D.t).length + D.width + H.size + g.size + a.size + pc.size + grow.size

theorem input_bounds (ind : LinearIndependent ℚ D.A.col) (H g a pc grow : ℕ) :
    Bounds D H g a pc grow (inputWidth D H g a pc grow) := by
  refine ⟨fun z hz => (D.word_fit hz).trans ?_,(InputBounds.input ind D.t).cols.trans ?_,
    LayerPrice.DataFits.of_wire ind _ ?_,
    ?_,?_,?_,?_,?_⟩ <;> unfold inputWidth <;> omega

theorem input_fees (entry : Entry D H g a s) (grow : ℕ) :
    fees D H g a grow s.pc ≤ Unit (inputWidth D H g a s.pc grow) :=
  (input_bounds entry.full ..).fees_le entry.full

/-- Measured on the incoming words, before rational division. -/
structure Raw (D : Data m n) (b : ℕ) : Prop where
  num : bits (D.x : ℤ) ≤ b
  den : bits (D.y : ℤ) ≤ b
  marginNum : bits D.b ≤ b
  marginDen : bits D.q ≤ b

def rawWidth (D : Data m n) :=
  max (max (bits (D.x : ℤ)) (bits (D.y : ℤ))) (max (bits D.b) (bits D.q))

theorem raw_iff : rawWidth D ≤ b ↔ Raw D b := by
  rw [rawWidth,max_le_iff,max_le_iff,max_le_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,
    fun h => ⟨⟨h.num,h.den⟩,h.marginNum,h.marginDen⟩⟩

theorem Raw.mono (h : Raw D b) {c : ℕ} (le : b ≤ c) : Raw D c :=
  raw_iff.mp ((raw_iff.mpr h).trans le)

theorem movement (entry : Entry D H g a s) :
    D.moves.size ≤ H.size ∧ D.us.length.size ≤ H.size ∧
    bits (s.mem 183) = D.moves.size ∧ bits (s.mem 184) = D.us.length.size := by
  have addr := entry.save.inputs.movesEnd
  have count := Nat.le_mul_of_pos_right D.us.length entry.positive
  obtain ⟨_,_,_,_,_,ptr,len,_⟩ := entry.save.source
  rw [ptr,len]
  exact ⟨Nat.size_le_size (by omega), Nat.size_le_size (by omega), rfl, rfl⟩

/-- Only the initial cursor, PC, growth and explicit payloads are needed.
No restriction is imposed on unused registers or old scratch. -/
theorem of_wire (entry : Entry D H g a s)
    (len : (cvpBits D.A D.t).length ≤ b) (raw : Raw D b) (cap : D.a.size ≤ b)
    (cur : H.size ≤ b) (pos : s.pc.size ≤ b) (growth : grow.size ≤ b) :
    Bounds D H g a s.pc grow b := by
  have data := LayerPrice.DataFits.of_wire entry.full D.t len
  have ptr {p k : ℕ} (le : p+k ≤ H) : p.size ≤ b :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans le)).trans cur
  have io := entry.save.inputs
  obtain ⟨moves,count,_⟩ := movement entry
  have split := entry.split
  have depth : D.d ≤ n := by omega
  refine ⟨descriptor_iff.mpr ?_,data.rank,data.mono (by omega),cur,
    ptr entry.lay.stop,ptr entry.extent,pos,growth⟩
  exact ⟨(Setup.size_self _).trans data.ambient,(Setup.size_self _).trans data.rank,
    ptr io.fieldsEnd,ptr io.matrixEnd,ptr io.targetEnd,moves.trans cur,count.trans cur,
    (Setup.size_self _).trans (depth.trans data.rank),cap,raw.num,raw.den,
    (Twice.denominator_bits D.A D.t).trans len,raw.marginNum,raw.marginDen⟩

/-- Extra bits for arbitrary representations may be supplied independently
of the table certificate for the normalized values. -/
theorem table_bounds (entry : Entry D H g a s) (tab : TableInput D.A D.t q δ L)
    (wire : W L ≤ b) (raw : Raw D b) (cap : D.a.size ≤ b)
    (cur : H.size ≤ b) (pos : s.pc.size ≤ b) (growth : grow.size ≤ b) :
    Bounds D H g a s.pc grow b :=
  of_wire entry (tab.target.length.trans wire) raw cap cur pos growth

theorem table_fees (entry : Entry D H g a s) (tab : TableInput D.A D.t q δ L) (grow : ℕ) :
    fees D H g a grow s.pc ≤
      Unit (W L + rawWidth D + D.a.size + H.size + s.pc.size + grow.size) := by
  apply fees_le entry
  apply table_bounds entry tab _ (raw_iff.mp _) <;> omega

def margin (D : Data m n) : ℚ := (D.b : ℚ) / D.q

/-- The public query, its actual encoding and the count exponent.
The split field is already controlled by the machine entry. -/
structure Original (D : Data m n) (q δ : ℚ) (L : ℕ) : Prop where
  input : TableInput D.A D.t q δ L
  decoded : variance D = q
  tolerance : margin D = δ
  valid : 0 < D.x ∧ 0 < D.y ∧ 0 < D.q
  raw : Raw D (W L)
  exponent : D.a ≤ n

/-- Only bit allowances for the cursor, PC and growth supplement the
original wire length. -/
def wireWidth (L h p k : ℕ) := W L + h + p + k

def wireUnit (L h p k : ℕ) := Unit (wireWidth L h p k)

theorem wireWidth_rate {h p k : Cost} (hh : HasRate h 0) (hp : HasRate p 0)
    (hk : HasRate k 0) : HasRate (fun n L => wireWidth L (h n L) (p n L) (k n L)) 0 :=
  ((InputBounds.W_rate.add hh).add hp).add hk

theorem wireUnit_rate {h p k : Cost} (hh : HasRate h 0) (hp : HasRate p 0)
    (hk : HasRate k 0) : HasRate (fun n L => wireUnit L (h n L) (p n L) (k n L)) 0 :=
  Unit_rate (wireWidth_rate hh hp hk)

theorem wireUnit_address_rate {H pc grow : Cost} {ρ σ τ : ℝ}
    (hh : HasRate H ρ) (hp : HasRate pc σ) (hk : HasRate grow τ) :
    HasRate (fun n L => wireUnit L (H n L).size (pc n L).size (grow n L).size) 0 :=
  wireUnit_rate (LinkRate.addressBits_rate hh) (LinkRate.addressBits_rate hp)
    (LinkRate.addressBits_rate hk)

variable {h p k : ℕ}

theorem Original.bounds (o : Original D q δ L) (entry : Entry D H g a s)
    (cur : H.size ≤ h) (pos : s.pc.size ≤ p) (growth : grow.size ≤ k) :
    Bounds D H g a s.pc grow (wireWidth L h p k) := by
  have le : W L ≤ wireWidth L h p k := by unfold wireWidth; omega
  have rank := (InputBounds.input o.input.independent D.t).cols.trans o.input.target.length
  apply table_bounds entry o.input le (o.raw.mono le)
    ((Setup.size_self _).trans (o.exponent.trans (rank.trans le))) <;> unfold wireWidth <;> omega

theorem Original.fees_le (o : Original D q δ L) (entry : Entry D H g a s)
    (cur : H.size ≤ h) (pos : s.pc.size ≤ p) (growth : grow.size ≤ k) :
    fees D H g a grow s.pc ≤ wireUnit L h p k :=
  (o.bounds entry cur pos growth).fees_le entry.full

/-- Both the descriptor and the column/cache scale use the denominator
of the current query, even for the second orientation of a warm trial. -/
theorem Original.canonical (o : Original D q δ L) :
    (Twice.inputDen D.A D.t) = CVPBase.Distance.denominator D.A D.t ∧
    (Twice.inputDen D.A D.t).size ≤ W L ∧
    ChartPack.Small (LevelReuse.prepare D.A D.t) (LayerPrice.expanded (W L)) ∧
    WindowStep.inputBits (LevelReuse.prepare D.A D.t) (ListSpine.seed D) ≤
      LayerPrice.expanded (W L) := by
  have data := LayerPrice.DataFits.of_wire o.input.independent D.t o.input.target.length
  exact ⟨Twice.inputDen_eq ..,data.denominator,
    cache_input o.input.independent data ⟨o.raw.num,o.raw.den⟩⟩

/-- The pointers are the actual input addresses. The location of the
future forest and the correction workspace play no role in this meter. -/
def request (site : FuelRate.Site) (A : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n))
    (d cap : ℕ) (pair : Grid.Width) (num den : ℤ) : Data m n :=
  ⟨A,t,us,site.p,site.plan.matrix,site.plan.target,site.plan.moves,d,cap,pair.1,pair.2,num,den⟩

/-- A direct way to consume TableInput if the caller stores reduced
pairs. Grid occurrences with unreduced words are handled separately. -/
theorem normalized (tab : TableInput A t q δ L) (site : FuelRate.Site)
    (us : List (Coeff n)) (d : ℕ) {cap : ℕ} (hc : cap ≤ n) :
    Original (request site A t us d cap (q.num.natAbs,q.den) δ.num δ.den) q δ L := by
  have num := Rat.num_pos.mpr tab.scale.positive
  obtain ⟨x,y⟩ := tab.scale.fits.size
  obtain ⟨u,v⟩ := tab.marginFits.size
  refine ⟨tab,?_,?_,⟨Int.natAbs_pos.mpr num.ne',q.den_pos,Int.natCast_pos.mpr δ.den_pos⟩,
    ⟨x,y,u,v⟩,hc⟩
  · change (((q.num.natAbs : ℤ) : ℚ) / ((q.den : ℤ) : ℚ)) = q
    rw [Int.natAbs_of_nonneg num.le, Int.cast_natCast, Rat.num_div_den]
  · change (δ.num : ℚ) / ((δ.den : ℤ) : ℚ) = δ
    rw [Int.cast_natCast, Rat.num_div_den]

#print axioms descriptor_sum
#print axioms input_bounds
#print axioms input_fees
#print axioms raw_iff
#print axioms Raw.mono
#print axioms movement
#print axioms of_wire
#print axioms table_bounds
#print axioms table_fees
#print axioms wireWidth_rate
#print axioms wireUnit_rate
#print axioms wireUnit_address_rate
#print axioms Original.bounds
#print axioms Original.fees_le
#print axioms Original.canonical
#print axioms normalized

end CVPRelease.ListMeter
