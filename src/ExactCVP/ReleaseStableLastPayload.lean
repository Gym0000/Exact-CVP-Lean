import ExactCVP.ReleaseStableLastBounds

/-!
# Reading the result by original ID

The output words are indices into the unchanged logical payload stream.
This interface also handles records with extra fields, where the pairwise
test compares a projection of each record.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u src ids out b : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {before : Memory} {α : Type*}

/-- The RAM array indexes precisely the requested payload list in order.
Each index also certifies the test against every later input position. -/
structure Indexes (s : Memory) (out : ℕ) (g : Fin u → α) (r : α → α → Prop)
    (result : List α) : Prop where
  count : s 22 = (result.length : ℤ)
  read : ∀ j : Fin result.length, ∃ i : Fin u,
    s (out+j.val) = (i.val : ℤ) ∧ g i = result.get j ∧ ∀ k, i < k → r (g i) (g k)

/-- A logical list equality can be used directly at a physical output slot. -/
theorem Output.indexes (h : Output before ids out f s) (g : Fin u → α) {r : α → α → Prop}
    (test : ∀ i j, f i ≠ f j → r (g i) (g j)) {result : List α}
    (eq : (lastIDs f).map g = result) : Indexes s out g r result := by
  subst result
  refine ⟨by simpa using h.count, ?_⟩
  intro j
  have lt : j.val < (lastIDs f).length := by simpa using j.isLt
  let i := (lastIDs f)[j.val]
  have mem : i ∈ lastIDs f := List.getElem_mem lt
  refine ⟨i, (Radix.ids_iff.mpr h.words) j.val lt, ?_, fun k hk =>
    test i k ((mem_lastIDs f i).mp mem k hk)⟩
  simp [i, List.get_eq_getElem]

/-- Generic last-per-class selection. This statement concerns the order
of records even when equal keys leave other fields unequal. -/
theorem stableLast_pwFilter_run (l : List α) {key : Fin l.length → ℕ}
    (r : α → α → Prop) [DecidableRel r]
    (eq : ∀ i j, key i ≠ key j ↔ r (l.get i) (l.get j))
    (lay : Layout w src ids out l.length b) (bound : ∀ i, key i < 2^b)
    (input : Input m src ids out b key) :
    Runs w stableLast m (ticks l.length b) (Distinct.sortDistinctWrites ids out l.length)
      (fun v => Result m src ids out b key v ∧
        (lastIDs key).map l.get = l.pwFilter r ∧ Indexes v out l.get r (l.pwFilter r)) := by
  have order := map_get_pwFilter l r eq
  apply (stableLast_run_width lay bound input).result
  intro v _ result
  exact ⟨result, order, result.output.indexes l.get (fun i j => (eq i j).mp) order⟩

/-- A version with the comparison given as equality of projected values. -/
theorem map_projection {β : Type*} [DecidableEq β] (l : List α) (project : α → β)
    {key : Fin l.length → ℕ}
    (eq : ∀ i j, key i = key j ↔ project (l.get i) = project (l.get j)) :
    (lastIDs key).map l.get = l.pwFilter (fun x y => project x ≠ project y) :=
  map_get_pwFilter l _ (fun i j => not_congr (eq i j))

end CVPRelease.StableLast
