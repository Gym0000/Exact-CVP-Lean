import ExactCVP.ReleaseDedupPayloadRun

/-! # What is at each returned address -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

variable {α : Type}

/-- Transport the exact last-occurrence filter along a positional interpretation.
No injectivity of the interpretation or of the projection is required. -/
theorem payload_list {xs : List α} (g : α → Fin m → ℤ) {A : IntTable xs.length m}
    (fit : FitsTable w A) (eq : ∀ i, A i = g (xs.get i)) :
    (chosen w A).map xs.get = Twice.keepRows g xs := by
  apply KeyOrder.payload
  intro i j
  rw [PackRows.keys_eq_iff fit, eq, eq]

theorem payload_ofFn (f : Fin r → α) (g : α → Fin m → ℤ)
    (fit : FitsTable w X) (eq : ∀ i, X i = g (f i)) :
    (chosen w X).map f = Twice.keepRows g (List.ofFn f) := by
  suffices ∀ xs : List α, ∀ e : xs.length = r, (∀ i, xs.get i = f (i.cast e)) →
      (chosen w X).map f = Twice.keepRows g xs from
    this (List.ofFn f) List.length_ofFn (by intro i; rw [List.get_eq_getElem, List.getElem_ofFn]; rfl)
  intro xs e h
  subst r
  have rep : xs.get = f := funext h
  subst f
  exact payload_list g fit eq

theorem materialized_at {p d : ℕ} {g : α → Fin d → ℤ} {xs : List α}
    (h : Materialized z p (xs.map g)) (j : Fin xs.length) :
    Edge.RowAt z (p+j.val*d) (g (xs.get j)) := by
  have hj : j.val < (xs.map g).length := by simp
  simpa [List.get_eq_getElem] using h.table ⟨j.val, hj⟩

theorem Result.count (h : Result s B src dst w X Y z) :
    z 22 = ((chosen w X).length : ℤ) := h.selected.count

theorem Result.positions (h : Result s B src dst w X Y z) :
    WordsAt z B.ids ((chosen w X).map fun i => (i.val : ℤ)) := h.selected.words

theorem Result.increasing (h : Result s B src dst w X Y z) (i j : Fin (chosen w X).length)
    (lt : i < j) : z (B.ids+i.val) < z (B.ids+j.val) :=
  h.selected.increasing i j lt

theorem Result.views (h : Result s B src dst w X Y z) :
    List.ofFn (Edge.tableView z B.dest (z 22).toNat m) = TableRows.distinct (List.ofFn X) ∧
    List.ofFn (Edge.tableView z dst (z 22).toNat 2) = (chosen w X).map Y :=
  ⟨h.rows.view.trans (DistinctRows.chosen_order h.fit), h.pairs.view⟩

/-- Every output index has one position word, a whole signed row and both
payload words from precisely that position. Later occurrences all differ. -/
theorem Result.read (h : Result s B src dst w X Y z) (j : Fin (chosen w X).length) :
    let i := (chosen w X).get j
    z (B.ids+j.val) = (i.val : ℤ) ∧
    (∀ c : Fin m, z (B.dest+j.val*m+c.val) = X i c) ∧
    z (dst+j.val*2) = Y i 0 ∧ z (dst+j.val*2+1) = Y i 1 ∧
    ∀ a, i < a → X i ≠ X a :=
  ⟨h.selected.read j, materialized_at h.rows j, materialized_at h.pairs j 0,
    materialized_at h.pairs j 1, (DistinctRows.mem_chosen h.fit _).mp (List.get_mem _ j)⟩

/-- The cells are copied verbatim from *entry* memory, even if both
payload words occur at several positions. -/
theorem Result.copied (h : Result s B src dst w X Y z)
    (p : Preserved B src dst r m (chosen w X).length s z) (j : Fin (chosen w X).length) :
    let i := (chosen w X).get j
    (∀ c : Fin m, z (B.dest+j.val*m+c.val) = s (B.source+i.val*m+c.val)) ∧
    (∀ c : Fin 2, z (dst+j.val*2+c.val) = s (src+i.val*2+c.val)) := by
  let i := (chosen w X).get j
  refine ⟨fun c => ?_, fun c => ?_⟩
  · exact (materialized_at h.rows j c).trans
      ((h.input.rows i c).symm.trans (p.source _ (Edge.row_mem B.source i c)))
  · exact (materialized_at h.pairs j c).trans
      ((h.input.pairs i c).symm.trans (p.pairs _ (Edge.row_mem src i c)))

/-- Conversely, every input has exactly one matching output slot. The two
words in that slot come from the greatest index in its row class. -/
theorem Result.last (h : Result s B src dst w X Y z) (a : Fin r) :
    ∃! j : Fin (chosen w X).length,
      let i := (chosen w X).get j
      X i = X a ∧ z (B.ids+j.val) = (i.val : ℤ) ∧ (∀ b, X b = X a → b ≤ i) ∧
      (∀ c : Fin m, z (B.dest+j.val*m+c.val) = X a c) ∧
      z (dst+j.val*2) = Y i 0 ∧ z (dst+j.val*2+1) = Y i 1 := by
  have mem : PackRows.keys w X a ∈ (List.finRange r).map (PackRows.keys w X) :=
    List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
  have uniq : ∃! j : Fin (chosen w X).length,
      X ((chosen w X).get j) = X a ∧
      z (B.ids+j.val) = (((chosen w X).get j).val : ℤ) ∧
      ∀ b, X b = X a → b ≤ (chosen w X).get j := by
    simpa only [chosen, PackRows.keys_eq_iff h.fit] using h.selected.last_at mem
  obtain ⟨j, ⟨eq, pos, last⟩, unique⟩ := uniq
  obtain ⟨_, row, left, right, _⟩ := h.read j
  exact ⟨j, ⟨eq, pos, last, fun c => (row c).trans (congrFun eq c), left, right⟩,
    fun k hk => unique k ⟨hk.1, hk.2.1, hk.2.2.1⟩⟩

/-- Projection-specific order and physical tables, expressed without any
reference to sorting, ranks within sorted runs or a chosen tie policy. -/
theorem Result.projection (h : Result s B src dst w X Y z) (f : Fin r → α)
    (g : α → Fin m → ℤ) (encode : α → Fin 2 → ℤ)
    (rows : ∀ i, X i = g (f i)) (pairs : ∀ i, Y i = encode (f i)) :
    let kept := Twice.keepRows g (List.ofFn f)
    (chosen w X).map f = kept ∧
    StableLast.Indexes z B.ids f (fun a b => g a ≠ g b) kept ∧
    Materialized z B.dest (kept.map g) ∧ Materialized z dst (kept.map encode) := by
  have eq := payload_ofFn f g h.fit rows
  have cmp : ∀ i j, PackRows.keys w X i ≠ PackRows.keys w X j → g (f i) ≠ g (f j) := by
    intro i j ne same
    exact ne ((PackRows.keys_eq_iff h.fit i j).mpr (by rw [rows, rows, same]))
  refine ⟨eq, h.selected.indexes f cmp eq, ?_, ?_⟩
  · rw [← eq, List.map_map, ← (show X = g ∘ f from funext rows)]
    exact h.rows
  · rw [← eq, List.map_map, ← (show Y = encode ∘ f from funext pairs)]
    exact h.pairs

#print axioms materialized_at
#print axioms Result.count
#print axioms Result.positions
#print axioms payload_list
#print axioms payload_ofFn
#print axioms Result.views
#print axioms Result.read
#print axioms Result.copied
#print axioms Result.last
#print axioms Result.projection

end CVPRelease.DedupPayload
