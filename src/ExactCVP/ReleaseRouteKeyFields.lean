import ExactCVP.ReleaseRouteKeyPack

/-!
# Serializing the actual routed key types

Each unspent digit occupies one field. Its group is doubled and its side
goes in the low bit. The group being processed has a field of its own,
without a side. All n vector entries follow, even when some are zero.
-/

namespace CVPRelease.RouteKey

open CVP CVP.IntegerAveraging CVP.PairStream
open LinftySVP.Algorithm (addressBits)

variable {d m n N j J : ℕ}

/-- Serialize one *future* digit, retaining both group and side. -/
def digitWord (a : Digit N) : ℕ := 2 * a.1.val + a.2.toNat

theorem digitWord_injective : Function.Injective (digitWord (N := N)) := by
  rintro ⟨g, s⟩ ⟨h, t⟩ he
  change 2 * g.val + s.toNat = 2 * h.val + t.toNat at he
  have hs := s.toNat_le
  have ht := t.toNat_le
  have hg : g = h := Fin.ext (by omega)
  subst h
  have hst : s = t := by cases s <;> cases t <;> simp_all
  rw [hst]

theorem digitWord_lt (J : ℕ) (a : Digit N) : digitWord a < radix J N := by
  refine lt_of_lt_of_le ?_ (groups_fit J N)
  have hg := a.1.isLt
  have hs := a.2.toNat_le
  unfold digitWord
  omega

theorem digitWord_width (J : ℕ) (a : Digit N) :
    addressBits (2 * a.1.val) ≤ fieldBits J N ∧
    addressBits (digitWord a) ≤ fieldBits J N := by
  have h : addressBits (digitWord a) ≤ fieldBits J N := Nat.size_le.mpr (digitWord_lt J a)
  exact ⟨(Nat.size_le_size (Nat.le_add_right ..)).trans h, h⟩

/-- Domain of the signed-to-natural conversion for vector fields. -/
def Fits (J N : ℕ) (v : Vec n) : Prop := ∀ i, 0 ≤ v i ∧ v i < (radix J N : ℤ)

theorem fits_of_range {v : Vec n} (h : ∀ i, 0 ≤ v i ∧ v i < 2 ^ residueBits j)
    (hj : j ≤ J) (N : ℕ) : Fits J N v := by
  intro i
  obtain ⟨hl, hu⟩ := h i
  refine ⟨hl, hu.trans_le ?_⟩
  exact_mod_cast residues_fit hj N

theorem fits_vectorKey (M : BinaryFiber.Maps (15*d) m)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (hj : j ≤ J) (N : ℕ) (x : Vec n) :
    Fits J N (vectorKey M order j x) :=
  fits_of_range (vectorKey_range M order j x) hj N

theorem fits_parity (J N : ℕ) (x : Vec n) : Fits J N (digits 2 x) := by
  apply fits_of_range (j := 0) _ (Nat.zero_le J)
  intro i
  change 0 ≤ x i % 2 ∧ x i % 2 < 2
  omega

/-- Little-endian fields. The route includes the root for middle keys,
and is empty for a root key. In both cases g is the current group. -/
def fields (rs : List (Digit N)) (g : Fin N) (v : Vec n) : List ℕ :=
  rs.map digitWord ++ g.val :: List.ofFn (fun i => (v i).toNat)

theorem fields_length (rs : List (Digit N)) (g : Fin N) (v : Vec n) :
    (fields rs g v).length = rs.length + 1 + n := by
  simp only [fields, List.length_append, List.length_map, List.length_cons, List.length_ofFn]
  omega

theorem fields_lt (rs : List (Digit N)) (g : Fin N) {v : Vec n} (hv : Fits J N v) :
    ∀ a ∈ fields rs g v, a < radix J N := by
  intro a ha
  rcases List.mem_append.mp ha with hr | ht
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    exact digitWord_lt J u
  · rcases List.mem_cons.mp ht with rfl | hc
    · exact g.isLt.trans_le ((show N ≤ 2*N by omega).trans (groups_fit J N))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (Int.toNat_lt (hv i).1).mpr (hv i).2

theorem fields_eq_iff {rs ss : List (Digit N)} {g h : Fin N} {v u : Vec n}
    (len : rs.length = ss.length) (hv : Fits J N v) (hu : Fits J N u) :
    fields rs g v = fields ss h u ↔ rs = ss ∧ g = h ∧ v = u := by
  constructor
  · intro he
    have lens : (rs.map digitWord).length = (ss.map digitWord).length := by
      rw [List.length_map, List.length_map, len]
    obtain ⟨hr, ht⟩ := List.append_inj he lens
    obtain ⟨hg, hc⟩ := List.cons.inj ht
    refine ⟨List.map_injective_iff.mpr digitWord_injective hr, Fin.ext hg, ?_⟩
    funext i
    have hi : (v i).toNat = (u i).toNat := congrFun (List.ofFn_injective hc) i
    rw [← Int.toNat_of_nonneg (hv i).1, ← Int.toNat_of_nonneg (hu i).1, hi]
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem pack_fields_eq_iff {rs ss : List (Digit N)} {g h : Fin N} {v u : Vec n}
    (len : rs.length = ss.length) (hv : Fits J N v) (hu : Fits J N u) :
    pack (radix J N) (fields rs g v) = pack (radix J N) (fields ss h u) ↔
      rs = ss ∧ g = h ∧ v = u := by
  rw [pack_eq_iff (fields_lt rs g hv) (fields_lt ss h hu)
    (by rw [fields_length, fields_length, len])]
  exact fields_eq_iff len hv hu

theorem pack_fields_width (rs : List (Digit N)) (g : Fin N) {v : Vec n} (hv : Fits J N v) :
    addressBits (pack (radix J N) (fields rs g v)) ≤
      (rs.length + 1 + n) * fieldBits J N := by
  rw [← fields_length rs g v]
  exact pack_width (l := fieldBits J N) (fields_lt rs g hv)

/-- Pack the exact middle key used by the stream. No current side occurs
in this type. The first field is the entire root digit. -/
def packMid (J : ℕ) (k : MidKey N (Vec n)) : ℕ :=
  pack (radix J N) (fields (k.1 :: k.2.1) k.2.2.1 k.2.2.2)

/-- Pack the root group and all parity coordinates, with no route or side. -/
def packRoot (J : ℕ) (k : RootKey N (Vec n)) : ℕ :=
  pack (radix J N) (fields [] k.1 k.2)

theorem packMid_eq_iff {k t : MidKey N (Vec n)}
    (len : k.2.1.length = t.2.1.length) (hk : Fits J N k.2.2.2) (ht : Fits J N t.2.2.2) :
    packMid J k = packMid J t ↔ k = t := by
  obtain ⟨r, ds, g, v⟩ := k
  obtain ⟨s, es, h, u⟩ := t
  change ds.length = es.length at len
  unfold packMid
  rw [pack_fields_eq_iff (by simp only [List.length_cons, len]) hk ht]
  simp only [List.cons.injEq, Prod.mk.injEq, and_assoc]

theorem packRoot_eq_iff {k t : RootKey N (Vec n)}
    (hk : Fits J N k.2) (ht : Fits J N t.2) :
    packRoot J k = packRoot J t ↔ k = t := by
  obtain ⟨g, v⟩ := k
  obtain ⟨h, u⟩ := t
  unfold packRoot
  rw [pack_fields_eq_iff rfl hk ht]
  simp only [true_and, Prod.mk.injEq]

theorem packMid_width {k : MidKey N (Vec n)} (hk : Fits J N k.2.2.2) :
    addressBits (packMid J k) ≤ (k.2.1.length + 2 + n) * fieldBits J N :=
  pack_fields_width (k.1 :: k.2.1) k.2.2.1 hk

theorem packRoot_width {k : RootKey N (Vec n)} (hk : Fits J N k.2) :
    addressBits (packRoot J k) ≤ (1 + n) * fieldBits J N :=
  pack_fields_width [] k.1 hk

end CVPRelease.RouteKey
