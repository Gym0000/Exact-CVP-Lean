import ExactCVP.ReleaseOrigMeterSpace

/-!
# Widths at the original rank

The original signed columns and target use one common denominator. Their
representation gives bounds for both the rational reader and the integer
cache. The two variance words are measured before cancellation. The tape
estimate uses only the number of children, leaving their signed entries
as a separate obligation for the time bound.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (State bits)
open RootReturn (Data)
open ListSpine (children law variance pick seed Entry)
open OriginalCast (widen child columns rhs)
open ScalarBounds (ratBits ratBits_fraction)
open SpineLaw (depth confidence)

variable {m n l d r k w b H g a grow : ℕ} {D : Data m n} {C : children D}
  {s z : State} {hd : 15*D.d ≤ n}

/-- The only numerical data needed for the address-independent space estimate. -/
structure Fields (D : Data m n) (w : ℕ) : Prop where
  packed : LayerPrice.DataFits (GramScale.columns D.A D.t) (GramScale.rhs D.A D.t)
    (Twice.inputDen D.A D.t) w
  num : D.x.size ≤ w
  den : D.y.size ≤ w

/-- Coefficient magnitudes at the original residual rank, before reindexing. -/
def Signed (C : SpineLaw.Rows l) (w : ℕ) :=
  ∀ x ∈ C, ∀ j, (x j).natAbs.size ≤ w

def ChildFields (D : Data m n) (w : ℕ) :=
  ∀ C ∈ (law D).support, Signed C w

theorem Signed.table {xs : SpineLaw.Rows l} (h : Signed xs w) : Edge.FitsTable w xs.get :=
  fun i => h _ (List.get_mem _ i)

theorem Signed.of_erased {xs : SpineLaw.Rows l} (h : SpineBudget.Signed w (SpineLaw.erase xs)) :
    Signed xs w := by
  have read := h.read l
  rw [SpineLaw.read_erase] at read
  exact fun x hx => (read x hx).size

theorem Signed.cast (e : l = n) (h : Signed C w) :
    Signed (child e D.A (variance D) C) w := by
  subst l
  change Signed (SpineLaw.reindex rfl C) w
  rw [SpineLaw.reindex_self]
  exact h

theorem Signed.mono {xs : SpineLaw.Rows l} (h : Signed xs w) (le : w ≤ b) :
    Signed xs b := fun x hx j => (h x hx j).trans le

theorem Fields.of_wire (full : LinearIndependent ℚ D.A.col)
    (wire : (Spec.cvpBits D.A D.t).length ≤ w) (num : D.x.size ≤ w) (den : D.y.size ≤ w) :
    Fields D w := ⟨LayerPrice.DataFits.of_wire full _ wire,num,den⟩

theorem Fields.cast (h : Fields D w) (e : l = n) :
    LayerPrice.DataFits (columns e D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t) w := by
  subst l
  exact h.packed

/-- Recover reduced rational widths from signed packed words. The target
is handled even when the matrix has no columns. -/
theorem input_le {X : GramCore.Data m l} {y : GramCore.Column m} {den : ℤ}
    {A : Spec.Basis m l} {t : Fin m → ℚ} (h : LayerPrice.DataFits X y den w)
    (rep : GramRebase.Represents X y den A t) : LevelBits.inputWidth A t ≤ w := by
  have nz : den ≠ 0 := ne_of_gt rep.pos
  have divide {z : ℤ} {x : ℚ} (hz : bits z ≤ w) (eq : (z:ℚ) = den*x) :
      ratBits x ≤ w := by
    apply ratBits_fraction nz _ hz h.denominator
    rw [eq, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast nz : (den:ℚ) ≠ 0)]
  apply LevelBits.inputWidth_le_iff.mpr
  refine ⟨fun i j => CenterBits.fits_iff.mpr (divide (h.columns.1 j i) (rep.entry i j)),?_⟩
  intro i
  exact CenterBits.fits_iff.mpr (divide (h.columns.2 i)
    ((GramInteger.cast_apply y i).trans (congrFun rep.vector i)))

theorem Fields.variance_le (h : Fields D w) (pos : 0 < D.y) : ratBits (variance D) ≤ w :=
  ratBits_fraction (n := D.x) (d := D.y) (by exact_mod_cast pos.ne') rfl h.num h.den

/-- The literal register pair, including any common factor. -/
theorem raw_seed (h : Entry D H g a s) :
    s.mem 171 = (D.x:ℤ) ∧ s.mem 172 = (D.y:ℤ) ∧ OriginalCast.seed s.mem = seed D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,num,den,_⟩ := h.save.source
  exact ⟨num,den,by rw [OriginalCast.seed,num,den]; rfl⟩

theorem restored_seed (h : Entry D H g a s) (ready : ListSpine.Ready D H g a grow s C z) :
    z.mem 171 = s.mem 171 ∧ z.mem 172 = s.mem 172 ∧
      OriginalCast.seed z.mem = OriginalCast.seed s.mem := by
  have raw := (raw_seed h).2.2
  have eq := ready.seed_eq.trans raw.symm
  exact ⟨congrArg PickScan.Fraction.num eq,congrArg PickScan.Fraction.den eq,eq⟩

/-- A width for the reader before reserving its tape. -/
def readerWidth (n w : ℕ) :=
  w + Nat.pow (2*n) 3 + SpineBudget.levelLimit n + (8*n + confidence n + 5)

def spaceWidth (n w : ℕ) := readerWidth n w + HeadRate.tapeBound (readerWidth n w)

theorem reader_bounds (D : Data m n) (w : ℕ) :
    w ≤ readerWidth n w ∧ (pick D).index ≤ readerWidth n w ∧
    depth n (pick D).index + 1 ≤ readerWidth n w ∧
    8*n + confidence n + 5 ≤ readerWidth n w := by
  have hi : (pick D).index ≤ Pick.count n :=
    InputBounds.index_le (Projector.squares D.A) (variance D) n
  have idx := SpineBudget.index_le hi
  rw [← Nat.pow_eq] at idx
  have lev := SpineBudget.level_le hi
  unfold readerWidth
  omega

/-- The reader calculates its own index from the cast basis. -/
theorem reader_schedule (hd : 15*D.d ≤ n) (C : children D) (pos) :
    let q := reader hd C pos
    q.i = (pick D).index ∧ q.J = depth n (pick D).index + 1 ∧
    q.xs.length = C.length := by
  have i := (OriginalCast.index_eq (widen hd) D.A (variance D)).symm
  exact ⟨i,congrArg (fun j => depth n j + 1) i,OriginalCast.child_length _ C⟩

/-- These fields suffice to compute a tape length, regardless of the signed
values in any of the child rows. -/
structure ReaderFields (q : EndLeaf.Request d r m k) (b : ℕ) : Prop where
  ambient : m ≤ b
  rank : 15*d+r ≤ b
  orig : q.nOrig ≤ b
  index : q.i ≤ b
  level : q.J ≤ b
  wire : LevelBits.inputWidth q.A q.t ≤ b
  scale : ratBits q.Q ≤ b
  count : q.xs.length.size ≤ b

theorem reader_fields (h : Fields D w) (hy : 0 < D.y) (hd : 15*D.d ≤ n)
    (mem : C ∈ (law D).support) (pos) :
    ReaderFields (reader hd C pos) (readerWidth n w) := by
  obtain ⟨hw,hi,hj,hc⟩ := reader_bounds D w
  obtain ⟨i,j,len⟩ := reader_schedule hd C pos
  have data := h.cast (widen hd)
  refine ⟨data.ambient.trans hw,data.rank.trans hw,h.packed.rank.trans hw,
    i.trans_le hi,j.trans_le hj,?_,(h.variance_le hy).trans hw,?_⟩
  · exact (input_le data (OriginalCast.represents ..)).trans hw
  · rw [len]
    exact (count_bits mem).trans hc

theorem reader_size (h : Fields D w) (hy : 0 < D.y) (hd : 15*D.d ≤ n)
    (mem : C ∈ (law D).support) (words : Signed C w) (pos) :
    HeadRate.ReaderSize (reader hd C pos) (readerWidth n w) := by
  have r := reader_fields h hy hd mem pos
  exact ⟨r.ambient,r.rank,r.orig,r.index,r.level,r.wire,r.scale,r.count,
    HeadRate.child_iff.mpr (((words.cast (widen hd)).mono (reader_bounds D w).1).table)⟩

theorem ReaderFields.tape {q : EndLeaf.Request d r m k} (h : ReaderFields q b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) :
    q.reader.count ≤ HeadRate.tapeBound b := by
  have v : HeadRate.varianceBound b q.nOrig q.i ≤ HeadRate.varianceBound b b b :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.orig)
      (Nat.mul_le_mul_left _ h.index)) _
  have field : EndLeaf.fieldWidth q.base ≤ HeadRate.fieldBound b := by
    apply (LevelBits.H_mono h.ambient h.rank h.wire
      ((HeadRate.variance_le h.scale).trans v) h.level).trans
    apply (LevelBits.H_le_sixth ..).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine (HeadRate.count_le full pos h.count field).trans ?_
  have := h.orig
  have := q.hk.trans h.rank
  simp only [HeadRate.tapeBound,ForestCost.markCap,ScalarBounds.tapeBound_eq,Nat.pow_eq]
  gcongr

theorem tape_le (h : Fields D w) (hy : 0 < D.y) (full : LinearIndependent ℚ D.A.col)
    (pos : 0 < variance D) (hd : 15*D.d ≤ n) (mem : C ∈ (law D).support) :
    Tape hd C (spaceWidth n w) := by
  intro nonempty
  exact ((reader_fields h hy hd mem nonempty).tape (OriginalCast.full_cast (B := D.A) (widen hd) full) pos).trans
    (Nat.le_add_left ..)

theorem extra_of_fields (h : Fields D w) (hy : 0 < D.y) (full : LinearIndependent ℚ D.A.col)
    (pos : 0 < variance D) (hd : 15*D.d ≤ n) (ok : Allowed D) (mem : C ∈ (law D).support) :
    OriginalCast.extra hd D.A D.t (variance D) D.a C ≤ reserve n D.d D.a (spaceWidth n w) := by
  obtain ⟨hw,_,lev,_⟩ := reader_bounds D w
  have le : readerWidth n w ≤ spaceWidth n w := Nat.le_add_right ..
  exact extra_le hd ok mem (h.packed.ambient.trans (hw.trans le))
    (h.packed.rank.trans (hw.trans le)) ((Nat.le_succ _).trans (lev.trans le))
    (tape_le h hy full pos hd mem)

#print axioms readerWidth
#print axioms spaceWidth
#print axioms Signed.table
#print axioms Signed.of_erased
#print axioms Signed.cast
#print axioms Signed.mono
#print axioms Fields.of_wire
#print axioms Fields.cast
#print axioms Fields.variance_le
#print axioms raw_seed
#print axioms restored_seed
#print axioms input_le
#print axioms reader_bounds
#print axioms reader_schedule
#print axioms reader_fields
#print axioms reader_size
#print axioms ReaderFields.tape
#print axioms tape_le
#print axioms extra_of_fields

end CVPRelease.OrigMeter
