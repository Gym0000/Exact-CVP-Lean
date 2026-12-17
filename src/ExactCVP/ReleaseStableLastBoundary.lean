import ExactCVP.ReleaseStableLastPayload

/-! Boundary laws and concrete executions of the same fixed text. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u src ids out b : ℕ} {f : Fin u → ℕ} {m : Memory}

@[simp] theorem lastIDs_empty (f : Fin 0 → ℕ) : lastIDs f = [] := rfl

theorem lastIDs_injective (inj : Function.Injective f) : lastIDs f = List.finRange u :=
  List.pwFilter_eq_self.mpr ((List.pairwise_lt_finRange u).imp fun h => inj.ne h.ne)

theorem lastIDs_constant {g : Fin (u+1) → ℕ} (same : ∀ i, g i = g (Fin.last u)) :
    lastIDs g = [Fin.last u] := by
  apply (lastIDs_strict g).eq_of_mem_iff (by simp)
  intro i
  rw [mem_lastIDs, List.mem_singleton]
  constructor
  · intro last
    by_contra ne
    exact last (Fin.last u) (lt_of_le_of_ne (Fin.le_last i) ne) (same i)
  · rintro rfl j lt
    exact ((Fin.le_last j).not_gt lt).elim

/-- No table values are required when u = 0. All three pointers can
equal the window endpoint, and the bit loop still has its full charge. -/
theorem empty_run {key : Fin 0 → ℕ} (lay : Layout w src ids out 0 b)
    (a : Distinct.Args m src ids out 0) (count : m 206 = (b : ℤ)) :
    Runs w stableLast m (27*b+34) (Distinct.sortDistinctWrites ids out 0)
      (fun v => Result m src ids out b key v ∧ v 22 = 0) := by
  have input : Input m src ids out b key := ⟨a, count, fun i => Fin.elim0 i⟩
  rw [show 27*b+34 = ticks 0 b by simp [ticks, Nat.mul_comm]]
  apply (stableLast_run_width lay (fun i => Fin.elim0 i) input).result
  intro v _ result
  exact ⟨result, by simpa using result.output.count⟩

/-- At b = 0 all keys are zero. A nonempty input returns exactly one
word, the last original ID. This includes singleton inputs. -/
theorem zeroBits_run {g : Fin (u+1) → ℕ} (lay : Layout w src ids out (u+1) 0)
    (bound : ∀ i, g i < 2^0) (input : Input m src ids out 0 g) :
    Runs w stableLast m (67*(u+1)+34) (Distinct.sortDistinctWrites ids out (u+1))
      (fun v => Result m src ids out 0 g v ∧ v 22 = 1 ∧ v out = (u : ℤ)) := by
  have same : ∀ i, g i = g (Fin.last u) := by
    intro i
    have := bound i
    have := bound (Fin.last u)
    omega
  have eq := lastIDs_constant same
  rw [show 67*(u+1)+34 = ticks (u+1) 0 by simp [ticks]]
  apply (stableLast_run_width lay bound input).result
  intro v _ result
  have words := Radix.ids_iff.mpr result.output.words
  rw [eq] at words
  exact ⟨result, by simpa [eq] using result.output.count, by simpa using words 0 (by simp)⟩

namespace Boundary

/-- First-occurrence order, numerical key order and last-occurrence order
are all different here. The maximal three-bit key occurs at ID zero. -/
def sample : Fin 8 → ℕ := ([7,4,1,4,3,1,2,3] : List ℕ).get

theorem sample_order : lastIDs sample = [0,3,5,6,7] := by decide

theorem sample_keys : (lastIDs sample).map sample = [7,4,1,2,3] := by decide

theorem repeated_IDs : inOrder ([4,2,4,0,2] : List (Fin 5)) = [0,2,4] := by decide

/-- Two unequal records can collide on their first field. -/
theorem projected_records :
    let l : List (ℕ × ℕ) := [(2,10),(1,20),(2,30),(0,40),(1,50)]
    let key := fun i => (l.get i).1
    (lastIDs key).map l.get = l.pwFilter (fun x y => x.1 ≠ y.1) ∧
      (lastIDs key).map l.get = [(2,30),(0,40),(1,50)] := by
  dsimp only
  exact ⟨map_projection _ Prod.fst (fun _ _ => Iff.rfl), by decide⟩

def window : Window := ⟨258, 282, 0, by decide⟩

/-- Zero rows, zero bits, all three pointers at the exclusive upper limit.
Even the first word beyond the window is preserved. -/
theorem empty_at_limit (a : Distinct.Args m 282 282 282 0) (count : m 206 = 0) :
    Runs window stableLast m 34 (Distinct.sortDistinctWrites 282 282 0)
      (fun v => v 22 = 0 ∧ v 282 = m 282) := by
  have lay : Layout window 282 282 282 0 0 :=
    Layout.adjacent (w := window) (src := 282) (u := 0) (b := 0) (by decide) (by decide) (by decide)
  apply (empty_run (key := Fin.elim0) lay a count).result
  intro v fr h
  exact ⟨h.2, fr _ (by rw [Distinct.mem_sortDistinctWrites]; decide)⟩

/-- Proof fixture for the initial memory. Only descriptor words and keys
are installed. Old output, work range and scratch registers come from m. -/
noncomputable def install (m : Memory) : Memory :=
  let p := ((((m.update 200 266).update 201 274).update 202 8).update 204 258).update 206 3
  let q := (((p.update 266 7).update 267 4).update 268 1).update 269 4
  (((q.update 270 3).update 271 1).update 272 2).update 273 3

theorem sample_input (m : Memory) : Input (install m) 266 274 258 3 sample := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [install, Finsupp.update_apply]
  · simp [install, Finsupp.update_apply]
  · simp [install, Finsupp.update_apply]
  · simp [install, Finsupp.update_apply]
  · simp [install, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [install, Finsupp.update_apply, sample]

theorem sample_layout : Layout window 266 274 258 8 3 :=
  ⟨⟨by decide, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inr (by decide)⟩,
    Or.inl (by decide), Or.inr (by decide), by decide⟩

/-- An execution from every dirty background, with adjacent ranges in
output, key, scratch order. The final flag range ends at the window limit. -/
theorem sample_run (m : Memory) :
    Runs window stableLast (install m) 2184 (Distinct.sortDistinctWrites 274 258 8)
      (fun v => v 22 = 5 ∧ WordsAt v 258 [0,3,5,6,7] ∧
        WordsAt v 274 [1,0,0,1,0,1,1,1] ∧ ∀ j, 5 ≤ j → j < 8 → v (258+j) = m (258+j)) := by
  have bound : ∀ i, sample i < 2^3 := by decide
  have run := stableLast_run_by_length sample_layout.radix sample_layout.fresh bound
    (wordBits_pair sample_layout.width) (sample_input m)
  rw [sample_order] at run
  apply run.result
  intro v _ h
  obtain ⟨_, flags, words, count, tail⟩ := h.output
  rw [sample_order] at flags words count tail
  refine ⟨count, words, ?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    · exact flags 0
    · exact flags 1
    · exact flags 2
    · exact flags 3
    · exact flags 4
    · exact flags 5
    · exact flags 6
    · exact flags 7
  · intro j hj hu
    apply (tail j hj hu).trans
    have ne (k : ℕ) (h : k ≤ 206 ∨ 266 ≤ k) : 258+j ≠ k := by omega
    simp [install, Finsupp.update_apply, ne]

end Boundary

end CVPRelease.StableLast
