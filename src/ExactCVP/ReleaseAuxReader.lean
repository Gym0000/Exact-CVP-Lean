import ExactCVP.ReleaseCorrectRows

/-!
# Projected reader at an arbitrary number of columns

There are no shear rows at an auxiliary level, so its level subgroup is
the entire current group at every depth. The type conversion in 'erase'
removes the empty prefix from the column count and performs no copying.
-/
namespace CVPRelease.AuxReader
open CVP CVP.FixedMoves CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis
open CVP.ListCard GDD.Prob RationalChart CVPBase

structure Mark (m : ℕ) where
  bits : ℕ
  sample : Front.Bits bits → Vec m

variable {p m k n i j : ℕ} {q : ℚ} {s : ℝ}

abbrev Factory (p m : ℕ) :=
  (A : Spec.Basis p m) → (k : ℕ) → k ≤ m → (Fin p → ℚ) → ℚ →
    ℕ → ℕ → ℕ → List (Vec (m-k)) → Mark m

def raw (p m : ℕ) : Factory p (15*0+m) :=
  fun A _ hk t q n i J xs =>
    let reader := SeriesRows.prepare A hk t q n i J xs
    ⟨reader.count,reader.read (RationalReader.blanks 0 m)⟩

def erase (p m : ℕ) : Factory p m :=
  Eq.mp (congrArg (Factory p) (Nat.zero_add m)) (raw p m)

theorem top {G : Type} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M : BinaryFiber.Maps (15*0) m) (J : ℕ) :
    CircleKeys.level e M J = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  rw [CircleKeys.mem_level]
  exact fun i => Fin.elim0 i

noncomputable section

def Sound (n : ℕ) (reader : Factory p m) : Prop :=
  ∀ (A : Spec.Basis p m) (k : ℕ) (hk : k ≤ m) (t : Fin p → ℚ)
    (q : ℚ) (s : ℝ) (i j : ℕ) (xs : List (Vec (m-k)))
    (hA : LinearIndependent ℚ A.col) (hs : 0 < s), 4 ≤ n → m ≤ n → (q:ℝ) = s^2 →
    1 ≤ i → j+1 = 24*ell n*i → k = Pick.k (columnMap A) (Pick.r s n i) →
    CorrectRows.Good (Projector.image A k) (projectOff A k t) n (Pick.q s n i) xs →
    let r := reader A k hk t q n i (j+1) xs
    tvDist (Normal.mark ⊤ (Front.coordinates hA) (euclideanEmbedding t) (Slack.r_pos hs (j+1)))
      ((Poisson.uniform (Front.Bits r.bits)).map r.sample) ≤ Accuracy.error n

theorem raw_sound (n p m : ℕ) : Sound n (raw p m) := by
  intro A k hk t q s i j xs hA hs hn hm hq hi depth cut good
  let _ : DiscreteTopology (CommonTable.P (columnMap A) k) := by
    rw [← show groupOf (Projector.image A k) = CommonTable.P (columnMap A) k from
      Projector.image_chart_group A k]
    infer_instance
  have complete := (CorrectRows.at_cut A hk t hA xs i n s).mpr good
  have h := SeriesRows.accuracy A hk t hA xs (Nat.zero_le _) hn hm hs hq hi depth
    (Nat.zero_le _) cut complete (RationalReader.blanks 0 m)
  simp only [TreeHit.leaf,top] at h
  exact h

theorem sound (n p m : ℕ) : Sound n (erase p m) := by
  have push {a b : ℕ} (e : a = b) {f : Factory p a} (h : Sound n f) :
      Sound n (Eq.mp (congrArg (Factory p) e) f) := by
    subst b
    exact h
  exact push (Nat.zero_add m) (raw_sound n p m)

theorem accuracy (A : Spec.Basis p m) (hk : k ≤ m) (t : Fin p → ℚ)
    (xs : List (Vec (m-k))) (hA : LinearIndependent ℚ A.col)
    (e : groupOf A ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M : BinaryFiber.Maps (15*0) m)
    (hn : 4 ≤ n) (hm : m ≤ n) (hs : 0 < s) (hQ : (q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i) (cut : k = Pick.k (columnMap A) (Pick.r s n i))
    (good : CorrectRows.Good (Projector.image A k) (projectOff A k t) n (Pick.q s n i) xs) :
    let r := erase p m A k hk t q n i (j+1) xs
    tvDist (TreeHit.leaf e M (Front.coordinates hA) (Front.target t) hs (j+1))
      ((Poisson.uniform (Front.Bits r.bits)).map r.sample) ≤ Accuracy.error n := by
  rw [TreeHit.leaf, top]
  exact sound n p m A k hk t q s i j xs hA hs hn hm hQ hi depth cut good

end
end CVPRelease.AuxReader
