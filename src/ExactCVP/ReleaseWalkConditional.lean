import ExactCVP.ReleaseWalkSchedule

/-! # Success for a fixed good multiplier -/

namespace CVPRelease.Walk

open EndStatement CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {N P h r : ℕ} {x : Block N} {K : Kernel P} {η : ℝ}

/-- On the true path, OR of the seven exact decisions means precisely
that the candidate sum occurs. There is no claim for other states. -/
theorem on_path (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P)
    (hr : r < P^10 * 2^(h+3)) (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    OnPath x h (fun l m => (target hN x P (2^(h+3)) r l m).replay truth) := by
  intro l hl o ho m
  let D := 2^(h+3)
  let A := firstEdge x l m
  let B := secondEdge x l
  let C := thirdEdge x l
  let f := hashEdges (N := N) P D r
  have hd : 0 < D := Nat.two_pow_pos _
  have bound (E : Edge N) := hash_range hp (show 0 < (D : ℤ) by omega) r E
  have five : 5 ≤ P^10 := le_trans (by decide : 5 ≤ 2^10) (Nat.pow_le_pow_left hp 10)
  have correct (i j k : Fin N) :
      passes (blocks P) (total (f A) (f B) (f C) i j k) ↔ value x l (i,j,k) = m :=
    (outside_bad five hd hr good _ (truePath_mem x hl ho (i,j,k))).trans (zero_iff x l m i j k)
  simp only [target_replay, truth_iff, yes_iff]
  refine (tests_iff hN fit (blocks_ge hp) (bound A) (bound B) (bound C)).trans ?_
  constructor
  · rintro ⟨i,j,k,passed⟩
    exact ⟨(i,j,k),(correct i j k).mp passed⟩
  · rintro ⟨⟨i,j,k⟩,eq⟩
    exact ⟨i,j,k,(correct i j k).mpr eq⟩

theorem block_replay (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (hx : Fits x h)
    (hr : r < P^10 * 2^(h+3)) (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    (block hN x P h r).replay truth = some (minimum x 0) := by
  rw [block, descend_replay]
  exact trial_correct hN hx (on_path hN fit hp hr good)

/-- A single reference transcript suffices for the probability proof.
Its states are the true minima at every level, and all its queries
are valid. Its existence as a tree path makes no claim about its mass. -/
theorem true_trace (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (hx : Fits x h)
    (hr : r < P^10 * 2^(h+3)) (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    ∃ xs, (block hN x P h r).Trace xs (some (minimum x 0)) ∧
      xs.map Prod.fst = pathQueries hN x P (2^(h+3)) r h ∧
      ∀ qb ∈ xs, Valid qb.1 ∧ qb.2 = truth qb.1 := by
  obtain ⟨xs, tr, bits⟩ := (block hN x P h r).replay_trace truth
  rw [block_replay hN fit hp hx hr good] at tr
  refine ⟨xs, tr, ?_, fun qb hq => ⟨tr.valid (block_legal hN x hp h r) qb hq, bits qb hq⟩⟩
  refine descend_true_trace (out := some (minimum x 0)) (on_path hN fit hp hr good) le_rfl ?_ bits
  rw [minimum_top hN hx]
  exact tr

/-- Each call draws from the kernel for its actual input. The success
estimate charges only calls along the correct replay. -/
theorem block_success (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (hx : Fits x h)
    (ok : Accurate K η) (hr : r < P^10 * 2^(h+3))
    (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    1 - 28 * (h : ℝ) * η ≤ ((block hN x P h r).eval K (some (minimum x 0))).toReal := by
  obtain ⟨xs, tr, schedule, bits⟩ := true_trace hN fit hp hx hr good
  have len := congrArg List.length schedule
  rw [List.length_map, path_length] at len
  have hit := tr.hit ok bits
  rw [len, Nat.cast_mul, Nat.cast_ofNat] at hit
  exact hit

/-- The verifier is applied to the sampled result, including failures. -/
theorem checked_eval (hN : 0 < N) (x : Block N) (h r : ℕ) (K : Kernel P) :
    (checked hN x P h r).eval K = ((block hN x P h r).eval K).map (verify hN x) := by
  rw [checked, Tree.eval_chain]
  rfl

/-- Even on an unlucky trial a returned point has the exact claimed
encoded weight. This conclusion alone does not guarantee optimality. -/
theorem checked_sound {hN : 0 < N} {p : Coord N}
    (mem : some p ∈ ((checked hN x P h r).eval K).support) :
    some (value x 0 p) ∈ ((block hN x P h r).eval K).support ∧
      decode hN (value x 0 p) = p := by
  rw [checked_eval, PMF.mem_support_map_iff] at mem
  obtain ⟨result, hr, found⟩ := mem
  obtain ⟨eq, dec⟩ := verify_sound hN x found
  exact ⟨eq ▸ hr, dec⟩

theorem checked_success (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (hx : Fits x h)
    (ok : Accurate K η) (hr : r < P^10 * 2^(h+3))
    (good : r ∉ bad (P^10) (2^(h+3)) (truePath x h)) :
    1 - 28 * (h : ℝ) * η ≤
      ((checked hN x P h r).eval K (verify hN x (some (minimum x 0)))).toReal := by
  rw [checked_eval]
  have hit := block_success hN fit hp hx ok hr good
  let p := (block hN x P h r).eval K
  let a := some (minimum x 0)
  let v := verify hN x
  refine hit.trans (ENNReal.toReal_mono ((p.map v).apply_ne_top (v a)) ?_)
  change p a ≤ p.map v (v a)
  rw [← p.toOuterMeasure_apply_singleton, ← (p.map v).toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  exact p.toOuterMeasure.mono (Set.singleton_subset_iff.mpr rfl)

/-- Minimize the signed sum, then the base-N label (i, j, k), with k
the least significant digit. The input families use AB, BC, CA order. -/
def First (A B C : Edge N) (p : Coord N) : Prop :=
  ∀ q, original A B C p ≤ original A B C q ∧
    (original A B C p = original A B C q → label p ≤ label q)

theorem First.unique {A B C : Edge N} {p q : Coord N}
    (hp : First A B C p) (hq : First A B C q) : p = q := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have same := le_antisymm (hp q).1 (hq p).1
  have lab := le_antisymm ((hp q).2 same) ((hq p).2 same.symm)
  have eq : translated A B C p = translated A B C q := by
    have ep := translated_eq A B C p
    have eq := translated_eq A B C q
    omega
  have enc : value (encode A B C) 0 p = value (encode A B C) 0 q := by
    rw [encoded_eq, encoded_eq, lab, eq]
  exact (decode_encoded hN A B C p).symm.trans
    ((congrArg (decode hN) enc).trans (decode_encoded hN A B C q))

/-- The witness is fixed before the multiplier or any query answers
are drawn. This result also allows any larger admissible padding size. -/
theorem signed_conditional (hN : 0 < N) (A B C : Edge N) (fit : N ≤ P) (hp : 2 ≤ P)
    (hx : Fits (encode A B C) h) (ok : Accurate K η) :
    ∃ p, First A B C p ∧ ∀ r, r < P^10 * 2^(h+3) →
      r ∉ bad (P^10) (2^(h+3)) (truePath (encode A B C) h) →
      1 - 28 * (h : ℝ) * η ≤ ((checked hN (encode A B C) P h r).eval K (some p)).toReal := by
  obtain ⟨p, found, best⟩ := recover hN A B C
  refine ⟨p, best, fun r hr good => ?_⟩
  rw [← found]
  exact checked_success hN fit hp hx ok hr good

end CVPRelease.Walk
