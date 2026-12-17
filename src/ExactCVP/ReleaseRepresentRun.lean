import ExactCVP.ReleaseRepresentFrame

/-! # Composition and exact output in the original metric -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)
open ScoreRAM (scores)
open ParityKeys (keys)
open CleanList (representatives selectIds)
open CVPBase.Distance (squared)

variable {m n w : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s a v : Mem}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

/-- Readout in terms of the integers actually supplied, prior to any
interpretation of a common scale. -/
structure Output (s : Mem) (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) (v : Mem) : Prop where
  saved : Preserved B X V xs s v
  ready : Ready B X V xs v
  dense : DistinctRows.Materialized v B.dest ((ids X V xs).map xs.get)
  count : v 220 = ((ids X V xs).length : ℤ)
  values : Edge.RowAt v B.work.scores (scores X V xs.get)
  offsets : ∀ i : Fin xs.length, v (B.work.keys+i.val) = (keys xs i : ℤ)
  pairs : ParityKeys.readPairs B.work v =
    (Winners.pairs (keys xs) (scores X V xs.get)).map (fun q => (q.1.val, q.2.val))
  frame : SameOutside (writes B X V xs) s v

theorem Output.stream (h : Output s B X V xs v) : WinnerRAM.Stream B.work (ids X V xs) v :=
  ⟨fun j hj => h.ready.read ⟨j,hj⟩, h.count⟩

theorem Output.view (h : Output s B X V xs v) :
    WinnerRAM.readout B.work v = (ids X V xs).map (fun i => (i.val : ℤ)) := by
  rw [WinnerRAM.readout, h.count, Int.toNat_natCast]
  have eq := congrArg (List.map (fun i : Fin xs.length => (i.val : ℤ))) (List.ofFn_get (ids X V xs))
  rw [List.map_ofFn] at eq
  exact (congrArg List.ofFn (funext h.ready.read)).trans eq

/-- Copying the dense rows preserves the one-based last stamps and the
entire ordered stream, so the final memory still decodes the exact pairs. -/
theorem keep_pairs (lay : Layout W B xs.length m n) (h : Picked B X V xs a)
    (copy : SameOutside (copyWrites B (ids X V xs).length n) a v) :
    ParityKeys.readPairs B.work v =
      (Winners.pairs (keys xs) (scores X V xs.get)).map (fun q => (q.1.val, q.2.val)) := by
  obtain ⟨_, r⟩ := h.selection
  have keep {j : ℕ} (hj : j ∈ scratch B xs.length n) := lay.keep_scratch (ids_le xs) copy hj
  have count : a 220 = ((ids X V xs).length : ℤ) := r.count
  have read : WinnerRAM.readout B.work v = WinnerRAM.readout B.work a := by
    rw [WinnerRAM.readout, WinnerRAM.readout, lay.keep_count copy, count, Int.toNat_natCast]
    apply congrArg List.ofFn
    funext j
    have := ids_le (X := X) (V := V) xs
    exact keep (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))))
  rw [← r.pairs, ParityKeys.readPairs, ParityKeys.readPairs, read, r.view, List.map_map,
    List.map_map]
  apply List.map_congr_left
  intro i _
  have key : v (B.work.keys+i.val) = a (B.work.keys+i.val) :=
    keep (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by omega))))
  have stamp : v (B.work.last+keys xs i) = a (B.work.last+keys xs i) := by
    have := ParityKeys.keys_lt xs i
    exact keep (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr
      (.inl (WinnerRAM.mem_tables.mpr (.inl (by omega))))))
  simp only [Function.comp_apply, ParityKeys.pairAt, Int.toNat_natCast, key,
    r.ready.input.keys, stamp]

theorem output_of_copy (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (hs : Edge.Fits W.width (scores X V xs.get))
    (sel : SameOutside (selectWrites B xs (scores X V xs.get)) s a) (h : Picked B X V xs a)
    (copy : SameOutside (copyWrites B (ids X V xs).length n) a v)
    (ready : Ready B X V xs v) (dense : DistinctRows.Materialized v B.dest ((ids X V xs).map xs.get)) :
    Output s B X V xs v := by
  have fr := sel.union_trans copy
  obtain ⟨_, r⟩ := h.selection
  have keep {j : ℕ} (hj : j ∈ scratch B xs.length n) := lay.keep_scratch (ids_le xs) copy hj
  refine ⟨preserved lay input hs fr, ready, dense, (lay.keep_count copy).trans r.count,
    ?_, ?_, keep_pairs lay h copy, fr⟩
  · intro i
    exact (keep (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rg.mpr (by omega))))).trans
      (r.input.scores i)
  · intro i
    exact (keep (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by omega))))).trans
      (r.ready.input.keys i)

/-- Both adapters and all the loops are charged, including for empty inputs. -/
theorem integer_run (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width) :
    Runs W text s (ticksFor xs.length m n (ids X V xs).length) (writes B X V xs)
      (Output s B X V xs) := by
  apply (select_run lay input fit wide).seq
  intro a sel h
  apply (copy_run lay h (fit.coeff wide)).result
  exact fun _ copy out => output_of_copy lay input (fit.scores wide) sel h copy out.1 out.2

/-- Consumer interface. Both the dense output and the references into
the original table have the exact order specified by CleanList. -/
structure Result (s : Mem) (B : Bases) (A : Spec.Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) (v : Mem) : Prop where
  output : Output s B X V xs v
  rows : DistinctRows.Materialized v B.dest (representatives A t xs)
  words : WordsAt v B.work.out ((selectIds A t xs).map (fun p => (p.2 : ℤ)))
  readout : WinnerRAM.readout B.work v = (selectIds A t xs).map (fun p => (p.2 : ℤ))
  pairs : ParityKeys.readPairs B.work v = selectIds A t xs
  comparisons : ∀ i j : Fin xs.length,
    (v (B.work.scores+i.val) ≤ v (B.work.scores+j.val) ↔
      squared A t (xs.get i) ≤ squared A t (xs.get j)) ∧
    (v (B.work.scores+i.val) < v (B.work.scores+j.val) ↔
      squared A t (xs.get i) < squared A t (xs.get j)) ∧
    (v (B.work.scores+i.val) = v (B.work.scores+j.val) ↔
      squared A t (xs.get i) = squared A t (xs.get j))

theorem Output.result (h : Output s B X V xs v) (scale : Scaled A t e X V) :
    Result s B A t X V xs v := by
  refine ⟨h, scale.gather xs ▸ h.dense, ?_, h.view.trans (scale.stream xs),
    h.pairs.trans (scale.pairs xs), ?_⟩
  · rw [← scale.stream xs]
    exact h.stream.words
  · intro i j
    rw [h.values i, h.values j]
    exact ⟨scale.le _ _, scale.lt _ _, scale.tie _ _⟩

theorem Result.view (h : Result s B A t X V xs v) :
    List.ofFn (Edge.tableView v B.dest (v 22).toNat n) = representatives A t xs :=
  h.rows.view

theorem Result.count (h : Result s B A t X V xs v) :
    v 220 = ((representatives A t xs).length : ℤ) := by
  have eq := h.output.dense.count
  rw [List.length_map, ← h.output.count] at eq
  exact eq.symm.trans h.rows.count

theorem Result.first_minimum (h : Result s B A t X V xs v) {l i : ℕ}
    (mem : (l, i) ∈ ParityKeys.readPairs B.work v) :
    ∃ x y, xs[l]? = some x ∧ xs[i]? = some y ∧
      CVP.NearTable.parity x = CVP.NearTable.parity y ∧
      ∀ (j : ℕ) (z : Spec.Coeff n), xs[j]? = some z →
        CVP.NearTable.parity z = CVP.NearTable.parity x →
        j ≤ l ∧ squared A t y ≤ squared A t z ∧ (squared A t y = squared A t z → i ≤ j) := by
  rw [h.pairs] at mem
  exact CleanList.selectIds_spec A t mem

theorem run_precise (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) :
    Runs W text s (ticksFor xs.length m n (ids X V xs).length) (writes B X V xs)
      (Result s B A t X V xs) :=
  (integer_run lay input fit wide).result fun _ _ out => out.result scale

theorem ticksFor_le {k u : ℕ} (hk : k ≤ u) : ticksFor u m n k ≤ ticks u m n := by
  unfold ticks ticksFor copyTicks
  rw [DistinctRows.gather_rate, DistinctRows.gather_rate]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _) _

theorem run (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) :
    Runs W text s (ticks xs.length m n) (writes B X V xs) (Result s B A t X V xs) :=
  (run_precise lay input fit wide scale).mono (Finset.Subset.refl _)
    (ticksFor_le (ids_le xs)) fun _ _ h => h

#print axioms keep_pairs
#print axioms integer_run
#print axioms Output.result
#print axioms Result.view
#print axioms Result.count
#print axioms Result.first_minimum
#print axioms run_precise
#print axioms run

end CVPRelease.Represent
