import ExactCVP.ReleaseRadixPass

/-! Stable filtered prefixes and composition of the two scans. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs ys : List (Fin u)} {D : List (Fin u) → Memory → Prop} {fetch put : Text}

theorem take_step {k : ℕ} (hk : k < xs.length) (one : Bool) :
    ys ++ bucket f p one (xs.take (k+1)) =
      if select f p one xs[k] then (ys ++ bucket f p one (xs.take k)) ++ [xs[k]]
      else ys ++ bucket f p one (xs.take k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, bucket, List.filter_append]
  cases h : select f p one xs[k] <;> simp [h]

theorem bucket_le (k : ℕ) (one : Bool) :
    (bucket f p one (xs.take k)).length ≤ (bucket f p one xs).length := by
  have eq : bucket f p one xs = bucket f p one (xs.take k) ++ bucket f p one (xs.drop k) := by
    simp [bucket, ← List.filter_append]
  rw [eq, List.length_append]
  omega

theorem Medium.pass (h : Medium w src dst p f xs fetch put D) (one : Bool)
    (space : (ys ++ bucket f p one xs).length ≤ u) (init : Ready D ys m) :
    Runs w (sweep (visit fetch put one)) m (3 + (u*28+3)) (passWrites dst u)
      (Ready D (ys ++ bucket f p one xs)) := by
  let I (k : ℕ) := Ready D (ys ++ bucket f p one (xs.take k))
  have begin : I 0 m := by simpa [I, bucket] using init
  have stable : ∀ k {s v}, SameOutside motion s v → I k s → I k v := by
    rintro _ _ _ fr ⟨hs, count⟩
    exact ⟨h.preserve (fr.mono motion_sub) hs,
      (fr 22 (by simp [motion, show ctl = 256 from rfl])).trans count⟩
  have step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w (visit fetch put one) s 23 (inner dst u) (I (k+1)) := by
    intro k hk s idx unit inv
    have lt : k < xs.length := by rwa [h.len]
    unfold I
    rw [take_step lt]
    apply h.visit_run one lt inv idx unit
    intro hit
    have bound : (ys ++ bucket f p one (xs.take (k+1))).length ≤ u := by
      rw [List.length_append] at space ⊢
      exact (Nat.add_le_add_left (bucket_le _ _) _).trans space
    rw [take_step lt, ite_eq_left hit, List.length_append, List.length_singleton] at bound
    exact bound
  have r := sweep_run I h.fit.room h.fit.count h.fit.destHigh (h.args init.1).rows begin stable step
  have full : xs.take u = xs := List.take_of_length_le h.len.le
  simpa only [I, full] using r

theorem save_run {k : ℕ} (room : 256 < w.hi) (hk : k ≤ w.hi) (count : m 22 = (k : ℤ)) :
    Runs w saveSplit m 2 {205} (fun v => v 205 = (k : ℤ)) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, count, wk, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, count]

theorem reset_run (room : 256 < w.hi) :
    Runs w (.atom (.const r[22] 0)) m 1 {22} (fun v => v 22 = 0) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [Named.Op.lower, Op.writeAddress]
  · simp [Named.Op.lower, Op.eval]

/-- The cursor counts successful stores, so it is exactly the zero-bucket length
between the scans. The second scan preserves the saved split. -/
theorem Medium.run (h : Medium w src dst p f xs fetch put D) (init : D [] m) :
    Runs w (twoPass fetch put) m (56*u+15) (writes dst u)
      (fun v => Ready D (scatter f p xs) v ∧ v 205 = ((bucket f p false xs).length : ℤ)) := by
  have span : (bucket f p false xs ++ bucket f p true xs).length = u :=
    (scatter_length f p xs).trans h.len
  have zero : (bucket f p false xs).length ≤ u := by rw [List.length_append] at span; omega
  have reset : Runs w (.atom (.const r[22] 0)) m 1 (writes dst u) (Ready D []) :=
    (reset_run h.fit.room).mono (by simp [mem_writes]) le_rfl
      (fun _ fr hz => ⟨h.preserve (fr.mono (by simp [mem_local])) init, hz⟩)
  have sub : passWrites dst u ⊆ writes dst u := Finset.subset_insert _ _
  rw [show 56*u+15 = 1+((3+(u*28+3))+(2+(3+(u*28+3)))) by omega]
  apply reset.seq_same
  intro v _ hv
  have first := h.pass false (by simpa using zero) hv
  rw [List.nil_append] at first
  apply (first.mono sub le_rfl (next := Ready D (bucket f p false xs)) (fun _ _ a => a)).seq_same
  intro z _ hz
  have save := save_run h.fit.room (zero.trans h.fit.count) hz.2
  refine (save.mono (F := writes dst u) (by simp [mem_writes]) le_rfl
    (next := fun s => Ready D (bucket f p false xs) s ∧
      s 205 = ((bucket f p false xs).length : ℤ)) ?_).seq_same ?_
  · intro s fr split
    exact ⟨⟨h.preserve (fr.mono (by simp [mem_local])) hz.1, (fr _ (by simp)).trans hz.2⟩, split⟩
  · rintro s _ ⟨hs, split⟩
    exact (h.pass true span.le hs).mono sub le_rfl (fun _ fr a =>
      ⟨a, (fr _ (split_out h.fit.destHigh)).trans split⟩)

end CVPRelease.Radix
