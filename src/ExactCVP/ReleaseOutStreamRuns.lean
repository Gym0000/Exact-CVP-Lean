import ExactCVP.ReleaseOutStreamTrace

/-!
# Public frames and bounded library runs

The footprint in every public run ends at the returned cursor. The
allocation bound is used only to establish safety and separation.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {m u : Memory} {a p q n k d : ℕ} {reply : Bool} {xs : List ℤ}
  {bs : List Bool}

/-- The exact writes respect the caller's larger scratch allowance. -/
def allowance (p d : ℕ) : Finset ℕ :=
  rg 20 40 ∪ {200,201} ∪ rg 205 11 ∪ {ctl} ∪ rg p d

theorem writes_allowed (p d : ℕ) : writes p d ⊆ allowance p d := by
  intro i hi
  rw [mem_writes, mem_scratch] at hi
  simp only [allowance, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg, show ctl = 256 from rfl]
  omega

namespace Result

theorem allowed (h : Result m p bs u) : SameOutside (allowance p (1+bs.length)) m u :=
  h.frame.mono (writes_allowed ..)

/-- The three input registers and the whole high caller bank survive. -/
theorem kept (h : Result m p bs u) (i : ℕ)
    (hi : (202 ≤ i ∧ i ≤ 204) ∨ (216 ≤ i ∧ i ≤ 255)) : u i = m i := by
  have := h.low
  exact h.frame i (by rw [mem_writes, mem_scratch]; omega)

/-- Every word from the first unused position onwards, including unreserved RAM. -/
theorem unused (h : Result m p bs u) (i : ℕ) (hi : p+1+bs.length ≤ i) : u i = m i := by
  have := h.low
  exact h.frame i (by rw [mem_writes, mem_scratch]; omega)

/-- The entire slack interval for a given total reservation of d words. -/
theorem slack (h : Result m p bs u) (d : ℕ) :
    ∀ i ∈ rg (p+1+bs.length) (d-(1+bs.length)), u i = m i :=
  fun i hi => h.unused i (mem_rg.mp hi).1

theorem source (h : Result m p bs u) : Install.Source p bs u := ⟨h.header, h.tags⟩

theorem read (h : Result m p bs u) (i : ℕ) (hi : i ≤ bs.length) :
    u (p+i) = loadBits bs i := h.source.read i hi

/-- Physical words, including the count as the first word. -/
theorem words (h : Result m p bs u) : WordsAt u p ((bs.length : ℤ) :: bs.map tag) := by
  refine wordsAt_cons.mpr ⟨h.header, ?_⟩
  rintro ⟨i, hi⟩
  rw [List.length_map] at hi
  simpa only [List.get_eq_getElem, Fin.val_mk, List.getElem_map] using h.tags ⟨i, hi⟩

theorem input (h : Result m p bs u) (lo : 257 < a)
    (sep : Disjoint (rg a xs.length) (rg p (1+bs.length))) (src : Input m a p xs) :
    Input u a p xs :=
  ⟨(h.kept 202 (by decide)).trans src.base, (h.kept 203 (by decide)).trans src.count,
   (h.kept 204 (by decide)).trans src.dest,
   wordsAt_frame src.data h.frame (protect_source lo sep)⟩

theorem input_of_layout (h : Result m p (message reply xs) u)
    (layout : Layout w reply a p xs.length k) (wide : Widths xs k) (src : Input m a p xs) :
    Input u a p xs :=
  h.input layout.srcLow (layout.disjoint wide) src

end Result

theorem Layout.of_apart (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a+n ≤ w.hi) (dstHi : p+capacity reply n k ≤ w.hi)
    (sep : apart a n p (capacity reply n k)) : Layout w reply a p n k :=
  ⟨srcLow, dstLow, srcHi, dstHi, apart_disjoint sep⟩

/-- A sufficient accounting window derived from the two intervals.
The contents of this window need no initialization beyond the input. -/
def window (reply : Bool) (a p n k : ℕ) : Window :=
  ⟨258, max (a+n) (p+capacity reply n k), k, by decide⟩

theorem layout_window (srcLow : 257 < a) (dstLow : 257 < p)
    (sep : Disjoint (rg a n) (rg p (capacity reply n k))) :
    Layout (window reply a p n k) reply a p n k :=
  ⟨srcLow, dstLow, le_max_left .., le_max_right .., sep⟩

/-- Library execution at the exact instruction count, with the actual write prefix. -/
theorem encoder_runs_exact (layout : Layout w reply a p xs.length k)
    (input : Input m a p xs) (wide : Widths xs k) (width : k ≤ w.width) :
    Runs w (encoder reply) m (cost reply xs) (writes p (1+(message reply xs).length))
      (Complete m a p xs.length (message reply xs)) := by
  obtain ⟨u, path, out⟩ := encoder_trace layout input wide width
  exact ⟨u, _, path.steps, le_rfl, out, path.frame, path.writes⟩

/-- Bounded execution with no precomputed length in the input. -/
theorem encoder_runs (layout : Layout w reply a p xs.length k)
    (input : Input m a p xs) (wide : Widths xs k) (width : k ≤ w.width) :
    Runs w (encoder reply) m (ticks reply xs.length k) (writes p (1+(message reply xs).length))
      (Complete m a p xs.length (message reply xs)) :=
  (encoder_runs_exact layout input wide width).mono (Finset.Subset.refl _)
    (wide.cost_le reply) (fun _ _ h => h)

/-- No accounting parameters are required from a caller with separated intervals. -/
theorem encoder_of_bound (srcLow : 257 < a) (dstLow : 257 < p)
    (sep : Disjoint (rg a xs.length) (rg p (capacity reply xs.length k)))
    (input : Input m a p xs) (wide : Widths xs k) :
    Runs (window reply a p xs.length k) (encoder reply) m (14+26*(xs.length*(k+1)))
      (writes p (1+(message reply xs).length))
      (fun u => Complete m a p xs.length (message reply xs) u ∧ Input u a p xs) := by
  have layout := layout_window srcLow dstLow sep
  apply (encoder_runs layout input wide le_rfl).mono (Finset.Subset.refl _) (ticks_linear ..)
  exact fun _ _ out => ⟨out, out.toResult.input_of_layout layout wide input⟩

/-- The ordinary list encoder. The result has one header followed by the canonical tags. -/
theorem stream_runs (layout : Layout w false a p xs.length k)
    (input : Input m a p xs) (wide : Widths xs k) (width : k ≤ w.width) :
    Runs w stream m (ticks false xs.length k) (writes p (1+(encode xs).length))
      (Complete m a p xs.length (encode xs)) :=
  encoder_runs layout input wide width

theorem widths_ofFn {x : Fin n → ℤ} (h : ∀ i, bits (x i) ≤ k) :
    Widths (List.ofFn x) k := by
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact h i

theorem input_ofFn {x : Fin n → ℤ} (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ))
    (dest : m 204 = (p : ℤ)) (src : ∀ i, m (a+i.val) = x i) :
    Input m a p (List.ofFn x) := by
  refine ⟨base, by rw [List.length_ofFn]; exact count, dest, ?_⟩
  rintro ⟨i, hi⟩
  rw [List.length_ofFn] at hi
  simpa only [List.get_eq_getElem, Fin.val_mk, List.getElem_ofFn] using src ⟨i, hi⟩

/-- The same loop, preceded by one true marker. The field count is the rank. -/
theorem answer_runs (x : Spec.Coeff n) (layout : Layout w true a p n k)
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ))
    (src : ∀ i, m (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ k) (width : k ≤ w.width) :
    Runs w answer m (ticks true n k) (writes p (1+(Spec.answer x).length))
      (Complete m a p n (Spec.answer x)) := by
  have h := encoder_runs (xs := List.ofFn x) (reply := true) (a := a) (p := p) (w := w)
    (k := k) (by rwa [List.length_ofFn]) (input_ofFn base count dest src)
    (widths_ofFn wide) width
  rw [List.length_ofFn] at h
  exact h

/-- Failure has a four-cell write set and does not read the source registers. -/
theorem failure_runs (lo : 257 < p) (hi : p+2 ≤ w.hi) (dest : m 204 = (p : ℤ)) :
    Runs w failure m 5 {201,208,p,p+1}
      (fun u => Result m p [false] u ∧ u p = 1 ∧ u (p+1) = 1 ∧ u ctl = m ctl) := by
  obtain ⟨u, path, out⟩ := failure_trace lo hi dest
  refine ⟨u, _, path.steps, le_rfl, ⟨out, out.header, out.tags ⟨0, by decide⟩,
    path.frame _ ?_⟩, path.frame, path.writes⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
  omega

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.Result.words
#print axioms CVPRelease.OutStream.encoder_runs
#print axioms CVPRelease.OutStream.encoder_of_bound
#print axioms CVPRelease.OutStream.stream_runs
#print axioms CVPRelease.OutStream.answer_runs
#print axioms CVPRelease.OutStream.failure_runs
