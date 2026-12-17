import ExactCVP.ReleaseDistinct
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseEdge
import ExactCVP.ReleasePackRowsBounds
import ExactCVP.ReleasePackRowsDistinct
import ExactCVP.ReleasePackRowsBoundary
import ExactCVP.ReleasePackRowsFormula

/-!
# Physical signed row packing and stable distinct enumeration

* `packRows` reads 210 (row base), 211 (u), 212 (d), 213 (w) and 214 (key base).
  It returns the key base, u, one and (w+1)*d in 200, 202, 203 and 206.
  It keeps 201, 204 and the whole range 210 through 255.
* `pack_exact`, `pack_run` and `pack_placed` give the exact trace, composable
  execution and arbitrary placement. `pack_from_memory` uses only physical
  source words satisfying |x| < 2^w. `Packed.horner` gives the exact
  left fold over the signed integers, without any conversions to naturals.
* `pack_accesses` describes the indirect instructions in the caller program.
  `one_read` and `one_store` count the visits to each input and output word.
  `pack_rate` gives 15 + 6*w + u*(9*d + 13) instructions including the exits.
* `packDistinct_run` and `packDistinct_placed` use the preloaded ID stream at
  the pointer in 201 and the result buffer at the pointer in 204. The count
  in 22 is the cardinality of the distinct full rows in that stream.

The packer write set has u+12 words and the combined write set has
3*u+16 words. The transient in-place scatter needs two ID digits per word.
Neither program allocates storage indexed by a key.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m : Memory} {src dst ids out u d w : ℕ} {X : IntTable u d}
variable {xs : List (Fin u)}

/-- The width of a window sized for packing, including the machine's
address allowance for data and the caller's code. -/
theorem pack_width (L : ℕ) (sized : W.width = keyBits w d + w) :
    (W.env L).width = w*d + w + d + addressBits (max W.hi L) + 2 := by
  simp only [Window.env, sized, keyBits]
  ring

/-- Directly from the entry memory and an arbitrary caller. The window
needs only the payload bits in addition to its automatic address allowance. -/
theorem pack_from_memory_placed (P : Program) (s : State) (L : ℕ)
    (lay : Layout W src dst u d) (args : Args s.mem src dst u d w)
    (hx : ∀ k < u*d, |s.mem (src+k)| < (2 : ℤ)^w) (budget : keyBits w d + w ≤ W.width)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) (limit : s.pc + 40 ≤ L) :
    ∃ z : State, run P (packTicks u d w) s = PMF.pure z ∧
      z.pc = s.pc + 40 ∧ z.halted = false ∧
      Packed s.mem src dst w (Edge.tableView s.mem src u d) z.mem ∧
      (∀ i : Fin u, z.mem (dst+i.val) =
        (List.ofFn (Edge.rowView s.mem (src+i.val*d) d)).foldl
          (fun a x => a * (2 * 2^w) + (x + 2^w)) 0) ∧
      LinkedBounds.PrefixBounds P s (packTicks u d w) W.hi (W.env L).width ∧
      z.time ≤ s.time + W.unit L * (15 * (1+w+u*(d+1))) ∧
      WritePrefix P s (packTicks u d w) (packWrites dst u) ∧
      ∀ k ≤ packTicks u d w, ∀ v ∈ (run P k s).support, Preserved src dst u d s.mem v.mem := by
  have hw : Edge.RegionFits s.mem src (u*d) w := fun k hk => fits_iff.mpr (hx k hk)
  obtain ⟨z, path, pc, running, post, span, cost, writes, frame⟩ :=
    pack_placed lay ⟨args, fun _ _ => rfl⟩ hw.rows (width_fits budget) P s rfl live code L limit
  exact ⟨z, path, pc, running, post, post.horner hw.rows, span.prefix,
    cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (pack_rate u d w).2) _), writes, frame⟩

/-- A sufficient window payload for the composed program. The machine
already supplies one address width, including the size of u. -/
theorem distinct_width (lay : Layout W src dst u d)
    (budget : max (keyBits w d + w) u.size ≤ W.width) :
    sortWidth u d w ≤ (W.env 0).width := by
  obtain ⟨data, pair⟩ := max_le_iff.mp budget
  have addr : u.size ≤ addressBits W.hi := Nat.size_le_size lay.count
  refine max_le_iff.mpr ⟨width_fits data, ?_⟩
  simp only [Window.env, Nat.max_zero]
  omega

/-- With disjoint input, ID and result regions the entire signed table
is preserved throughout the composed program. -/
theorem SortFrame.table {v : Memory} (frame : SortFrame src dst ids out u d m v)
    (sep : Disjoint (rg src (u*d)) (rg ids u ∪ rg out u)) (table : Edge.TableAt m src X) :
    Edge.TableAt v src X :=
  fun i j => (frame.source sep _ (Edge.row_mem src i j)).trans (table i j)

/-- Single-call interface for the two fixed texts with raw memory as input. -/
theorem packDistinct_from_memory (lay : SortLayout W src dst ids out u d)
    (args : Args m src dst u d w) (hx : ∀ k < u*d, |m (src+k)| < (2 : ℤ)^w)
    (budget : max (keyBits w d + w) u.size ≤ W.width) (stream : Stream m ids out xs) :
    Runs W packDistinct m (distinctTicks u d w) (distinctWrites dst ids out u)
      (Sorted m src dst ids out w (Edge.tableView m src u d) xs) := by
  have hw : Edge.RegionFits m src (u*d) w := fun k hk => fits_iff.mpr (hx k hk)
  obtain ⟨wide, pairs⟩ := sortWidth_fits (distinct_width lay.pack budget)
  exact packDistinct_run lay ⟨args, fun _ _ => rfl⟩ hw.rows wide pairs stream

/-- The scatter and scan take data-dependent branches. The returned k
is the actual number of ticks. -/
theorem packDistinct_placed (lay : SortLayout W src dst ids out u d)
    (input : Input src dst w X m) (hx : Edge.FitsTable w X)
    (wide : wordWidth w d ≤ (W.env 0).width) (pairs : Radix.PairFits W u)
    (stream : Stream m ids out xs) (P : Program) (s : State) (hm : s.mem = m)
    (live : s.halted = false) (code : At P s.pc (distinctProgram s.pc))
    (L : ℕ) (limit : s.pc + 156 ≤ L) :
    ∃ (z : State) (k : ℕ), k ≤ distinctTicks u d w ∧ run P k s = PMF.pure z ∧
      z.pc = s.pc + 156 ∧ z.halted = false ∧ Sorted m src dst ids out w X xs z.mem ∧
      Span W L P s z k ∧ z.time ≤ s.time + W.unit L * k ∧
      z.time ≤ s.time + W.unit L * distinctTicks u d w ∧
      WritePrefix P s k (distinctWrites dst ids out u) ∧
      ∀ j ≤ k, ∀ v ∈ (run P j s).support, SortFrame src dst ids out u d m v.mem := by
  obtain ⟨v, k, steps, bound, post, fr, writes⟩ :=
    packDistinct_run lay input hx wide pairs stream
  have path : Edge.ExactRun W packDistinct m v k (distinctWrites dst ids out u) :=
    ⟨steps, fr, writes⟩
  obtain ⟨z, pc, running, result, span, cost, pre, frame⟩ :=
    path.placed (post := Sorted m src dst ids out w X xs) post P s hm live code L limit
  exact ⟨z, k, bound, span.run, pc, running, result, span, cost,
    cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _), pre,
    fun j hj y hy => sort_frame lay (frame j hj y hy)⟩

#print axioms packRows
#print axioms program
#print axioms packDistinct
#print axioms distinctProgram
#print axioms key
#print axioms keys
#print axioms packTicks
#print axioms distinctTicks
#print axioms packRows_clean
#print axioms packDistinct_clean
#print axioms key_lt
#print axioms key_eq_foldl
#print axioms key_eq_iff
#print axioms pack_rate
#print axioms pack_exact
#print axioms pack_run
#print axioms pack_placed
#print axioms pack_from_memory_placed
#print axioms pack_accesses
#print axioms one_read
#print axioms one_store
#print axioms pack_indirect_safe
#print axioms pack_width
#print axioms distinct_width
#print axioms packDistinct_run
#print axioms packDistinct_from_memory
#print axioms packDistinct_placed

end CVPRelease.PackRows
