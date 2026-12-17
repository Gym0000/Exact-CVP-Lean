import ExactCVP.ReleaseSparsePairsFrame

/-! # Exact composition for arbitrary signed integer tables -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {k H L : ℕ} {M : IntTable m n} {t : Fin m → ℤ}

/-- Include count bits even for a huge zero-stride input with an empty partner. -/
def pairWidth (w u v : ℕ) := max (w+2) (max u.size v.size)

/-- The two allowances separate the width of raw coordinates from the width
used for scoring. All bounds refer to operands supplied by the caller. -/
structure Bounds (w k : ℕ) (M : IntTable m n) (t : Fin m → ℤ)
    (X : IntTable u n) (Y : IntTable v n) (h : Coeff n) : Prop where
  left : FitsTable w X
  right : FitsTable w Y
  shift : Fits w h
  matrix : FitsTable k M
  target : Fits k t
  width : pairWidth w u v ≤ k

theorem Bounds.rows (fit : Bounds w k M t X Y h) : FitsTable k (rows X Y h) :=
  fun i j => (rows_fit fit.left fit.right fit.shift i j).trans
    ((le_max_left _ _).trans fit.width)

theorem Bounds.allowances (fit : Bounds w k M t X Y h)
    (wide : ScoreRAM.scoreWidth k m n + 1 ≤ (W.env 0).width) :
    w+2 ≤ (W.env 0).width ∧ LinftySVP.Algorithm.addressBits u ≤ (W.env 0).width ∧
      LinftySVP.Algorithm.addressBits v ≤ (W.env 0).width := by
  have widths := fit.width
  unfold pairWidth at widths
  unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth at wide
  change _ ∧ u.size ≤ _ ∧ v.size ≤ _
  omega

/-- Initial descriptor and read regions, computed row count, complete output
tables, endpoint cursors and a physically returned vector in each case. -/
structure Searched (D : Bases) (M : IntTable m n) (t : Fin m → ℤ) (X : IntTable u n)
    (Y : IntTable v n) (h : Coeff n) (s : LinftySVP.Algorithm.Memory) : Prop where
  input : Input D M t X Y h s
  count : s 215 = ((u*v : ℕ) : ℤ)
  scan : Scanned D M t (rows X Y h) s

theorem search_exact (lay : Layout W D m n u v) (input : Input D M t X Y h s)
    (fit : Bounds w k M t X Y h) (wide : ScoreRAM.scoreWidth k m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W searchText s b (searchTicks (u*v) m n) (searchWrites D (u*v) n) ∧
      Searched D M t X Y h b := by
  obtain ⟨sumWidth, hu, hv⟩ := fit.allowances wide
  obtain ⟨a, pairs, mat⟩ := pair_exact (lay.pair hu hv) input.pair fit.left fit.right fit.shift
    sumWidth
  have after := input.keep lay (pairs.frame.mono Finset.subset_union_left)
  obtain ⟨b, init, cur⟩ := answer_init lay.answer after.args.answer after.args.stride
  have initIn : answerInitWrites ⊆ searchWrites D (u*v) n :=
    init_sub.trans Finset.subset_union_left
  have ready := after.keep lay (init.frame.mono initIn)
  have count := (init.frame 215 (by decide)).trans mat.count
  have vals : TableAt b D.sums (rows X Y h) := by
    intro i j
    have := lay.sums.high
    apply Eq.trans _ (mat.values i j)
    apply init.frame
    simp only [answerInitWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨z, choose, result⟩ := guard_exact lay.guard (ready.table count vals) cur
    fit.matrix fit.target fit.rows wide
  have full : ExactRun W searchText s z (searchTicks (u*v) m n) (searchWrites D (u*v) n) :=
    (pairs.toExactRun.enlarge Finset.subset_union_left).seq
      ((init.enlarge initIn).seq (choose.enlarge Finset.subset_union_right))
  have free : 215 ∉ guardWrites D (u*v) n := by
    have := lay.scores.high
    have := lay.answer.high
    rw [guardWrites, Finset.mem_union, ScoreRAM.mem_selectWrites, mem_copyWrites]
    omega
  exact ⟨z, full, input.keep lay full.frame, (choose.frame _ free).trans count, result⟩

theorem search_contract (lay : Layout W D m n u v) (input : Input D M t X Y h s)
    (fit : Bounds w k M t X Y h) (wide : ScoreRAM.scoreWidth k m n + 1 ≤ (W.env 0).width) :
    Runs W searchText s (searchTicks (u*v) m n) (searchWrites D (u*v) n) (fun b =>
      Searched D M t X Y h b ∧ SameOutside (searchWrites D (u*v) n) s b) ∧
    PrefixIn searchText s (searchTicks (u*v) m n) (searchWrites D (u*v) n) ∧
    searchTicks (u*v) m n ≤ 64*((u*v+1)*(m+1)*(n+1)) := by
  obtain ⟨_, path, result⟩ := search_exact lay input fit wide
  exact ⟨path.runs ⟨result, path.frame⟩, path.writes, search_rate ..⟩

open Edge (tableView rowView RegionFits)

/-- A memory-only entry. Matrix, target, input rows and shift are the views
of the actual caller state. Nothing is required of the three output arrays. -/
theorem search_from_memory {P : LinftySVP.Algorithm.Program} {a : LinftySVP.Algorithm.State}
    (lay : Layout (ScoreRAM.window H k m n) D m n u v)
    (args : Args D m n u v a.mem)
    (hx : RegionFits a.mem D.x (u*n) w) (hy : RegionFits a.mem D.y (v*n) w)
    (hh : RegionFits a.mem D.shift n w) (hm : RegionFits a.mem D.matrix (m*n) k)
    (ht : RegionFits a.mem D.target m k) (width : pairWidth w u v ≤ k)
    (live : a.halted = false) (code : At P a.pc (searchProgram a.pc)) (limit : a.pc+129 ≤ L) :
    ∃ b, ScoreRAM.Returned H L k m n P a b 129 (searchTicks (u*v) m n)
        (64*((u*v+1)*(m+1)*(n+1))) (searchWrites D (u*v) n) ∧
      Searched D (tableView a.mem D.matrix m n) (rowView a.mem D.target m)
        (tableView a.mem D.x u n) (tableView a.mem D.y v n) (rowView a.mem D.shift n) b.mem := by
  have input : Input D (tableView a.mem D.matrix m n) (rowView a.mem D.target m)
      (tableView a.mem D.x u n) (tableView a.mem D.y v n) (rowView a.mem D.shift n) a.mem :=
    ⟨args, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨_, path, result⟩ := search_exact lay input
    ⟨hx.rows, hy.rows, fun i => hh _ i.isLt, hm.rows, fun i => ht _ i.isLt, width⟩
    (ScoreRAM.window_fits ..)
  exact ScoreRAM.returned_of_path (post := Searched D (tableView a.mem D.matrix m n)
    (rowView a.mem D.target m) (tableView a.mem D.x u n) (tableView a.mem D.y v n)
    (rowView a.mem D.shift n)) path result (search_rate ..) live code limit

#print axioms search_exact
#print axioms search_contract
#print axioms search_from_memory

end CVPRelease.SparsePairs
