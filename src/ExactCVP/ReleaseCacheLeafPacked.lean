import ExactCVP.ReleaseCacheLeafPrepare

/-! # A simultaneous raw input over arbitrary prior memory -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open LevelReuse (Cache)

variable {d r m c k p : ℕ} {q : Request d r m c} {C : Cache (15*d+r)}

structure Addresses where
  a : LeafPorts.Bases
  s : ShearRAM.Pointers
  v : VarianceRAM.Bases

/-- Pack the eight high sources first, then reserve the two destinations.
No clearing is required anywhere in the latter or in the batch workspace. -/
def packed (p n c N : ℕ) : Addresses :=
  let target := p+c*n
  let ds := target+c
  let es := ds+c
  let deltas := es+c
  let mat := deltas+c
  let sums := mat+n*n
  let table := sums+N
  let rows := table+N*(n-c)
  let pairs := rows+c*(2+2*n)
  ⟨⟨sums, table, rows, pairs, mat, pairs+2*c⟩, ⟨p, target, mat, rows⟩,
    ⟨ds, es, deltas, pairs⟩⟩

theorem packed_layout (q : Request d r m c) (high : 257 < p) :
    let b := packed p (15*d+r) c q.xs.length
    Layout q b.a b.s b.v := by
  intro b
  dsimp only [b]
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp only [packed] <;> omega
  · constructor <;> simp only [packed] <;> apply apart_disjoint <;> unfold apart <;> omega
  · constructor <;> simp only [packed] <;> first | omega | (unfold apart ShearRAM.rowLen; omega)
  · constructor <;> simp only [packed] <;> first | omega | (apply apart_disjoint; unfold apart; omega)
  all_goals simp only [packed]; apply apart_disjoint; unfold apart; omega

/-- Inclusive resident words computed by ordinary list sums. -/
def inclusive (q : Request d r m c) :=
  vw fun i : Fin q.xs.length =>
    Int.ofNat (((WeighAll.weights q.base.leaf.tab).take (i.val+1)).foldr (· + ·) 0)

theorem inclusive_eq (q : Request d r m c) : inclusive q = LeafPorts.cumulative q := by
  simp only [inclusive, ← List.sum_eq_foldr, LeafPorts.cumulative, ← Lookup.mass_through, Prefix.mass, WeighAll.weights]
  rfl

def payload (C : Cache (15*d+r)) (q : Request d r m c) :=
  let x := fields C q
  zm (ShearRAM.cacheLines C q.hk) ++
    (vw (ShearRAM.cacheTargets C q.hk) ++
    (vw x.d ++ (vw x.e ++ (vw x.delta ++ (zm (Shear.T q.M q.J) ++
    (inclusive q ++ q.xs.flatMap vw))))))

theorem payload_end (C : Cache (15*d+r)) (q : Request d r m c) (p : ℕ) :
    p + (payload C q).length = (packed p (15*d+r) c q.xs.length).a.rows := by
  simp only [payload, inclusive_eq, List.length_append, ShearRAM.matrix_length,
    show (LeafPorts.cumulative q).length = q.xs.length from List.length_ofFn,
    vw, List.length_ofFn, PickRow.flat_length, packed]
  omega

/-- Memory witnesses for the caller only. -/
private theorem put (old : Memory) (p : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u p xs ∧ SameOutside (rg p xs.length) old u := by
  induction xs generalizing p with
  | nil => exact ⟨old, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u, tail, frame⟩ := ih (p+1)
    refine ⟨u.update p x, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show p+1+i.val ≠ p by omega)]
      exact tail i
    · intro j hj
      rw [mem_rg, List.length_cons] at hj
      rw [Finsupp.update_apply, ite_eq_right (show j ≠ p by omega)]
      exact frame j (by rw [mem_rg]; omega)

def registers := rg 200 6 ∪ rg 210 6 ∪ {221} ∪ rg 223 8 ∪ rg 251 2

private theorem controls (C : Cache (15*d+r)) (q : Request d r m c) (b : Addresses)
    (k : ℕ) (old : Memory) :
    ∃ u, SameOutside registers old u ∧
      WordsAt u 200 (VarianceRAM.descriptor (fields C q) b.v) ∧
      WordsAt u 210 [(15*d+r : ℕ), c, b.s.line, b.s.target, b.s.matrix, b.s.dst] ∧
      u 221 = (q.xs.length : ℤ) ∧ WordsAt u 223 (LeafPorts.descriptor q b.a k) ∧
      WordsAt u 251 [c, b.v.qs] := by
  obtain ⟨m₁, e₁, h₁⟩ := put old 200 (VarianceRAM.descriptor (fields C q) b.v)
  obtain ⟨m₂, e₂, h₂⟩ := put m₁ 210 [(15*d+r : ℕ), c, b.s.line, b.s.target, b.s.matrix, b.s.dst]
  let m₃ := m₂.update 221 (q.xs.length : ℤ)
  have h₃ : SameOutside {221} m₂ m₃ := SameOutside.update_singleton m₂ 221 (q.xs.length : ℤ)
  obtain ⟨m₄, e₄, h₄⟩ := put m₃ 223 (LeafPorts.descriptor q b.a k)
  obtain ⟨u, e₅, h₅⟩ := put m₄ 251 [c, b.v.qs]
  have f := h₄.union_trans h₅
  have g := h₃.union_trans f
  refine ⟨u, (((h₁.union_trans h₂).union_trans h₃).union_trans h₄).union_trans h₅,
    wordsAt_frame e₁ (h₂.union_trans g) ?_, wordsAt_frame e₂ g ?_,
    (f 221 (by simp [mem_rg, LeafPorts.descriptor])).trans (by simp [m₃]),
    wordsAt_frame e₄ h₅ ?_, e₅⟩

  all_goals
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, Finset.mem_singleton, mem_rg, VarianceRAM.descriptor,
      LeafPorts.descriptor, List.length_cons, List.length_nil]
    omega

/-- For any old memory this leaves both output tables, all subsequent
workspace, the scalar stride and precision untouched at entry. -/
theorem packed_input (C : Cache (15*d+r)) (q : Request d r m c) (high : 257 < p)
    (k : ℕ) (old : Memory) :
    let b := packed p (15*d+r) c q.xs.length
    ∃ u, Layout q b.a b.s b.v ∧ Input C q b.a k b.s b.v u ∧
      SameOutside (registers ∪ rg p (payload C q).length) old u ∧
      u 254 = old 254 ∧ u 255 = old 255 ∧ ∀ j, b.a.rows ≤ j → u j = old j := by
  intro b
  obtain ⟨z, f, vd, sd, cnt, desc, cut⟩ := controls C q b k old
  obtain ⟨u, data, g⟩ := put z p (payload C q)
  have below {x : ℕ} {xs : List ℤ} (h : WordsAt z x xs) (low : x+xs.length ≤ 257) :
      WordsAt u x xs := wordsAt_frame h g (apart_disjoint (.inr (by omega)))
  have frame := f.union_trans g
  refine ⟨u, packed_layout q high, ?_, frame, ?_, ?_, ?_⟩
  · simp only [payload, inclusive_eq, ReverseRAM.array_append, ShearRAM.matrix_length,
      show (LeafPorts.cumulative q).length = q.xs.length from List.length_ofFn,
      show (vw (ShearRAM.cacheTargets C q.hk)).length = c from List.length_ofFn,
      show (vw (fields C q).d).length = c from List.length_ofFn,
      show (vw (fields C q).e).length = c from List.length_ofFn,
      show (vw (fields C q).delta).length = c from List.length_ofFn] at data
    obtain ⟨lines, targets, ds, es, deltas, mat, sums, records⟩ := data
    exact input_iff.mpr ⟨below vd (by simp), below sd (by simp),
      (g 221 (by rw [mem_rg]; omega)).trans cnt, below desc (by simp [LeafPorts.descriptor]),
      below cut (by simp), lines, targets, mat, ds, es, deltas, sums, records⟩
  · exact frame _ (by rw [Finset.mem_union, mem_rg]; exact not_or.mpr ⟨by decide, by omega⟩)
  · exact frame _ (by rw [Finset.mem_union, mem_rg]; exact not_or.mpr ⟨by decide, by omega⟩)
  · intro j hj
    have endAt : p + (payload C q).length = b.a.rows := payload_end ..
    apply frame
    simp only [registers, Finset.mem_union, Finset.mem_singleton, mem_rg]
    omega

#print axioms packed
#print axioms inclusive
#print axioms payload
#print axioms packed_layout
#print axioms packed_input

end CVPRelease.CacheLeaf
