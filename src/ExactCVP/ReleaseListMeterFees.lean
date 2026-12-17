import ExactCVP.ReleaseListMeterRate

/-!
# Charging the descriptor, the descent and the return

All bounds concern data before the computations. In particular the Gram
cache and the chosen index receive bounds here, and the return is priced
at the same ceiling as in the physical execution theorem.
-/

namespace CVPRelease.ListMeter

open LinftySVP.Algorithm (State bits)
open RootReturn (Data)
open ListSpine (Entry seed pick firstFee exitFee ceiling)
open LayerPrice (DataFits expanded le_expanded)
open GramScale (columns rhs)
open Spec (Basis)

variable {m n H g a pc grow b : ℕ} {D : Data m n} {s : State}

/-- The width is taken after the casts to machine words, including the
two unreduced variance words and both signed margin words. -/
def Descriptor (D : Data m n) (b : ℕ) : Prop := ∀ z ∈ D.words, bits z ≤ b

theorem descriptor_iff :
    Descriptor D b ↔ m.size ≤ b ∧ n.size ≤ b ∧ D.fields.size ≤ b ∧ D.matrix.size ≤ b ∧
      D.target.size ≤ b ∧ D.moves.size ≤ b ∧ D.us.length.size ≤ b ∧ D.d.size ≤ b ∧
      D.a.size ≤ b ∧ bits (D.x : ℤ) ≤ b ∧ bits (D.y : ℤ) ≤ b ∧
      (CVPBase.Distance.denominator D.A D.t).size ≤ b ∧ bits D.b ≤ b ∧ bits D.q ≤ b := by
  simp only [Descriptor, RootReturn.Data.words, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Setup.bits_nat]

theorem Descriptor.width (h : Descriptor D b) : D.width ≤ 14*b := by
  apply (List.sum_le_length_nsmul (D.words.map bits) b ?_).trans_eq
  · rw [List.length_map, nsmul_eq_mul]
    rfl
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact h y hy

theorem Descriptor.seed_fit (h : Descriptor D b) : SpineRise.Fits b (seed D) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,x,y,_⟩ := descriptor_iff.mp h
  exact ⟨x,y⟩

/-- The common denominator in word 12 is for this exact query. -/
theorem Descriptor.scale (h : Descriptor D b) :
    bits (Twice.inputDen D.A D.t : ℤ) ≤ b := by
  rw [Twice.inputDen_eq]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scale,_⟩ := descriptor_iff.mp h
  exact scale

theorem Descriptor.save (h : Descriptor D b) (cur : H.size ≤ b) :
    RootReturn.fee H D.width ≤ saveBound b :=
  RootReturn.charge_mono h.width ((descriptor_size H).trans (Nat.add_le_add_right cur _))

/-- A fully signed input pair is permitted for this width estimate.
No normalization, positivity or size bound on computed determinants is used. -/
theorem cache_input {A : Basis m n} {t : Fin m → ℚ} {p : PickScan.Fraction}
    (ind : LinearIndependent ℚ A.col)
    (data : DataFits (columns A t) (rhs A t) (Twice.inputDen A t) b)
    (pair : SpineRise.Fits b p) :
    ChartPack.Small (LevelReuse.prepare A t) (expanded b) ∧
    WindowStep.inputBits (LevelReuse.prepare A t) p ≤ expanded b := by
  have small : ChartPack.Small (LevelReuse.prepare A t) (expanded b) :=
    data.cache_small (GramRebase.original A t) ind
  have cache : AdjCheck.cacheBits (LevelReuse.prepare A t) ≤ expanded b :=
    AdjCheck.cacheBits_le.mpr ⟨fun i => small.entry i i, small.before⟩
  exact ⟨small,max_le cache (max_le small.scale
    (max_le (pair.num.trans (le_expanded b)) (pair.den.trans (le_expanded b))))⟩

/-- Physical input widths. The data condition can be discharged with
the length of the current query. The growth is also measured in bits. -/
structure Bounds (D : Data m n) (H g a pc grow b : ℕ) : Prop where
  root : Descriptor D b
  rank : n ≤ b
  data : DataFits (columns D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t) (2*b)
  cursor : H.size ≤ b
  columnsPtr : g.size ≤ b
  cachePtr : a.size ≤ b
  position : pc.size ≤ b
  growth : grow.size ≤ b

/-- A pointwise alternative to measuring the whole wire. Clearing uses
only the original signed numerators and the descriptor's scale. -/
theorem of_fields (root : Descriptor D b) (rows : m ≤ b) (rank : n ≤ b)
    (matrix : ∀ i j, bits (D.A i j).num ≤ b) (target : ∀ i, bits (D.t i).num ≤ b)
    (cur : H.size ≤ b) (cols : g.size ≤ b) (base : a.size ≤ b) (pos : pc.size ≤ b)
    (growth : grow.size ≤ b) : Bounds D H g a pc grow b := by
  have den : (Twice.inputDen D.A D.t).size ≤ b := root.scale
  have clear (q : ℚ) (hq : bits q.num ≤ b) :
      bits (CVPBase.Distance.clear (Twice.inputDen D.A D.t) q) ≤ 2*b := by
    rw [two_mul]
    exact (CVPBase.Distance.clear_size ..).trans (Nat.add_le_add hq den)
  exact ⟨root,rank,⟨by omega,by omega,
    ⟨fun j i => clear _ (matrix i j),fun i => clear _ (target i)⟩,
    root.scale.trans (by omega)⟩,cur,cols,base,pos,growth⟩

theorem Bounds.input (h : Bounds D H g a pc grow b) (ind : LinearIndependent ℚ D.A.col) :
    WindowStep.inputBits (LevelReuse.prepare D.A D.t) (seed D) ≤ cacheBound b := by
  have le : b ≤ 2*b := by omega
  have pair := h.root.seed_fit
  exact (cache_input ind h.data (p := seed D) ⟨pair.num.trans le,pair.den.trans le⟩).2

theorem down_le {F : ℕ} (rank : n ≤ b) (base : a.size ≤ b) (cur : H.size ≤ b)
    (fields : F ≤ cacheBound b) (pos : pc.size ≤ b) :
    DownStart.cost a (H+14) n F (pc+285) ≤ setupBound b + downBound b := by
  have nr := (Setup.size_self n).trans rank
  have hd := (descriptor_size H).trans (Nat.add_le_add_right cur 5)
  have endPC : (pc+285).size ≤ b+10 :=
    (show (pc+285).size ≤ pc.size+10 from offset_size pc 285).trans (Nat.add_le_add_right pos _)
  rw [DownStart.cost_eq]
  refine Nat.add_le_add ?_ (polynomial_mono rank nr fields ?_)
  · simp only [setupBound, Nat.pow_eq]
    gcongr
  · unfold downAddress
    gcongr

/-- A client with a bound on the resident diagonals and predecessors
can charge the prefix without measuring the ambient dimension in unary.
No reverse-growth allowance is needed at this point. -/
theorem firstFee_le (root : Descriptor D b) (rank : n ≤ b) (cur : H.size ≤ b)
    (base : a.size ≤ b) (pos : pc.size ≤ b)
    (cache : AdjCheck.cacheBits (LevelReuse.prepare D.A D.t) ≤ cacheBound b) :
    firstFee D H a pc ≤ firstBound b := by
  have le : b ≤ cacheBound b := (show b ≤ 2*b by omega).trans (le_expanded _)
  have den : bits (LevelReuse.prepare D.A D.t).denominator ≤ b := root.scale
  have fields : WindowStep.inputBits (LevelReuse.prepare D.A D.t) (seed D) ≤ cacheBound b :=
    max_le cache (max_le (den.trans le)
      (max_le (root.seed_fit.num.trans le) (root.seed_fit.den.trans le)))
  exact Nat.add_le_add (root.save cur) (down_le rank base cur fields pos)

/-- The entire deterministic prefix, including the actual save block. -/
theorem Bounds.first (h : Bounds D H g a pc grow b) (ind : LinearIndependent ℚ D.A.col) :
    firstFee D H a pc ≤ firstBound b :=
  firstFee_le h.root h.rank h.cursor h.cachePtr h.position
    ((le_max_left ..).trans (h.input ind))

theorem index_size (D : Data m n) (rank : n ≤ b) : (pick D).index.size ≤ (2*b)^3 := by
  have idx : (pick D).index ≤ Pick.count n := InputBounds.index_le ..
  exact (Setup.size_self _).trans ((SpineBudget.index_le idx).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ rank) _))

theorem Bounds.ceiling (h : Bounds D H g a pc grow b) :
    (ListSpine.ceiling D H g a grow).size ≤ ceilingBits b b b :=
  ceiling_size D g a h.cursor ((Setup.size_self n).trans h.rank) h.growth

theorem layer_le {F : ℕ} (root : Descriptor D b) (rank : n ≤ b)
    (cols : g.size ≤ b) (base : a.size ≤ b) (fr : F.size ≤ ceilingBits b b b) :
    DownStart.layerWidth n (pick D).index F
      g a D.d D.a (Twice.inputDen D.A D.t) ≤ returnBits b := by
  obtain ⟨_,nr,_,_,_,_,_,split,cap,_⟩ := descriptor_iff.mp root
  unfold DownStart.layerWidth returnBits
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add nr (index_size D rank)) fr) cols) root.scale) base) split) cap

theorem Bounds.layer (h : Bounds D H g a pc grow b) :
    DownStart.layerWidth n (pick D).index (ListSpine.ceiling D H g a grow)
      g a D.d D.a (Twice.inputDen D.A D.t) ≤ returnBits b :=
  layer_le h.root h.rank h.columnsPtr h.cachePtr h.ceiling

theorem return_address (cur : H.size ≤ b) (pos : pc.size ≤ b) :
    (max (H+14) (pc+5437+22)).size ≤ b+14 := by
  have endPC : (pc+5437+22).size ≤ pc.size+14 := offset_size pc 5459
  rcases le_total (H+14) (pc+5437+22) with le | le
  · rw [max_eq_right le]
    exact endPC.trans (Nat.add_le_add_right pos _)
  · rw [max_eq_left le]
    exact (descriptor_size H).trans (by omega)

theorem exitFee_le {F : ℕ} (root : Descriptor D b) (rank : n ≤ b) (cur : H.size ≤ b)
    (cols : g.size ≤ b) (base : a.size ≤ b) (pos : pc.size ≤ b) (fr : F.size ≤ ceilingBits b b b) :
    exitFee D H g a F (pc+5437) ≤ lastBound b := by
  have addr := return_address cur pos
  have words := layer_le root rank cols base fr
  rw [exitFee, DownStart.exit_cost_eq]
  simp only [lastBound, ReverseRAM.charge, Nat.pow_eq]
  gcongr

/-- Pay the exact return formula at the upper frontier, before seeing
any reverse traversal outcome. -/
theorem Bounds.last (h : Bounds D H g a pc grow b) :
    exitFee D H g a (ListSpine.ceiling D H g a grow) (pc+5437) ≤ lastBound b :=
  exitFee_le h.root h.rank h.cursor h.columnsPtr h.cachePtr h.position h.ceiling

noncomputable def fees (D : Data m n) (H g a grow pc : ℕ) :=
  firstFee D H a pc + exitFee D H g a (ceiling D H g a grow) (pc+5437)

/-- Direct binary interface for a premeasured cache. The only value
counted in unary is the rank that bounds the number of loop iterations. -/
theorem fees_of_bits (root : Descriptor D b) (rank : n ≤ b) (cur : H.size ≤ b)
    (cols : g.size ≤ b) (base : a.size ≤ b) (pos : pc.size ≤ b)
    (growth : grow.size ≤ b) (cache : AdjCheck.cacheBits (LevelReuse.prepare D.A D.t) ≤ b) :
    fees D H g a grow pc ≤ Unit b :=
  Nat.add_le_add (firstFee_le root rank cur base pos
    (cache.trans ((show b ≤ 2*b by omega).trans (le_expanded _))))
    (exitFee_le root rank cur cols base pos
      (ceiling_size D g a cur ((Setup.size_self _).trans rank) growth))

theorem Bounds.fees_le (h : Bounds D H g a pc grow b) (ind : LinearIndependent ℚ D.A.col) :
    fees D H g a grow pc ≤ Unit b :=
  Nat.add_le_add (h.first ind) h.last

theorem fees_le (entry : Entry D H g a s) (h : Bounds D H g a s.pc grow b) :
    firstFee D H a s.pc + exitFee D H g a (ceiling D H g a grow) (s.pc+5437) ≤ Unit b :=
  h.fees_le entry.full

#print axioms descriptor_iff
#print axioms Descriptor.width
#print axioms Descriptor.seed_fit
#print axioms Descriptor.scale
#print axioms Descriptor.save
#print axioms cache_input
#print axioms of_fields
#print axioms Bounds.input
#print axioms down_le
#print axioms firstFee_le
#print axioms index_size
#print axioms Bounds.ceiling
#print axioms layer_le
#print axioms Bounds.layer
#print axioms return_address
#print axioms exitFee_le
#print axioms fees_of_bits
#print axioms Bounds.first
#print axioms Bounds.last
#print axioms Bounds.fees_le
#print axioms fees_le

end CVPRelease.ListMeter
