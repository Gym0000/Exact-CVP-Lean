import ExactCVP.ReleaseScheduleRAM
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseSpillBoundary

/-!
# Fixed, paid register spills for the CVP main loop

* `saveText rs h` and `restoreText rs h` are returning texts. The default
  pointer register is 104. The fixed images `saveCode` and `restoreCode`
  work at every live placement. Only the offset is a literal in the text.
* `Valid h rs` requires distinct entries outside 20–22 and different
  from h. The only temporary is 20, or 21 when h itself is 20.
* `save_runs`, `restore_runs` and `surround_runs` compose in caller windows.
  `physical` chooses the exact source width for an unrestricted memory.
  `Return.control` exposes the clock, fuel and prefix guarantees together.
  `Return.store_at` and `Return.load_at` identify the actual indirect accesses.
* `sandwich` works across any supported middle execution on the same RAM.
  `sandwich_pure` gives the PMF equality for a deterministic middle.
  `sandwich_support` covers all branches when every exit is ready to reload.
* `main_save_placed`, `main_restore_placed` and `main_sandwich` use 230–255
  and pointer 104. Each image has length 78. `Return.main_prefix` protects
  100–119 at every prefix of either fragment.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {d : Direction} {h g : Reg} {rs : List Reg} {p w n : ℕ}
  {H : Program} {s t : State} {m u : Memory} {W : Window}

/-- The contiguous representation uses the caller's register order. -/
def snapshot (rs : List Reg) (m : Memory) : List ℤ := rs.map (fun r => m r.val)

theorem saved_iff : Ordered .save p rs m u ↔ WordsAt u p (snapshot rs m) := by
  have get (i : ℕ) (hi : i < rs.length) :
      (snapshot rs m)[i]'(by simpa only [snapshot, List.length_map]) = m rs[i].val := by
    simp only [snapshot, List.getElem_map]
  constructor
  · intro order i
    have hi : i.val < rs.length := by simpa only [snapshot, List.length_map] using i.isLt
    exact (order i.val hi).trans (get i.val hi).symm
  · intro words i hi
    exact (wordsAt_get words i (by simpa only [snapshot, List.length_map])).trans (get i hi)

theorem reloaded_iff : Ordered .restore p rs m u ↔ WordsAt m p (snapshot rs u) := by
  rw [← saved_iff]
  exact ⟨fun order i hi => (order i hi).symm, fun order i hi => (order i hi).symm⟩

/-- A library caller can choose the text of the middle computation freely. -/
def surround (h g : Reg) (rs : List Reg) (body : Text) : Text :=
  .seq (saveText rs h) (.seq body (restoreText rs g))

theorem surround_size (h g : Reg) (rs : List Reg) (body : Text) :
    (lowered (surround h g rs body)).size =
      3*rs.length + ((lowered body).size + 3*rs.length) := by
  change (lowered (text .save h rs)).size +
    ((lowered body).size + (lowered (text .restore g rs)).size) = _
  rw [text_size, text_size]

/-- The middle's own postcondition is available at its exit memory b.
Only the reload footprint separates b from the final memory. The middle
may have written the spill cells transiently and may use a different g. -/
theorem surround_runs {body : Text} {E : Finset ℕ} {post : Memory → Prop}
    (saveOK : Valid h rs) (loadOK : Valid g rs)
    (high : 258 ≤ p) (ptr : m h.val = (p : ℤ)) (room : p+rs.length ≤ W.hi)
    (wide : ∀ r ∈ rs, bits (m r.val) ≤ W.width)
    (middle : ∀ a, SameOutside (writes .save h p rs) m a →
      WordsAt a p (snapshot rs m) → a h.val = (p : ℤ) →
      Runs W body a n E (fun b => Kept p rs.length a b ∧ b g.val = (p : ℤ) ∧ post b)) :
    Runs W (surround h g rs body) m (3*rs.length + (n + 3*rs.length))
      (writes .save h p rs ∪ (E ∪ writes .restore g p rs))
      (fun v => (∀ r ∈ rs, v r.val = m r.val) ∧ v g.val = (p : ℤ) ∧
        ∃ b, post b ∧ SameOutside (writes .restore g p rs) b v) := by
  apply (save_runs saveOK high ptr room wide).seq
  rintro a fr ⟨order, base⟩
  apply (middle a fr (saved_iff.mp order) base).seq
  rintro b _ ⟨kept, next, result⟩
  have cells (i : ℕ) (hi : i < rs.length) : b (p+i) = m rs[i].val :=
    (kept i hi).trans (order i hi)
  have fit (i : ℕ) (hi : i < rs.length) : bits (b (p+i)) ≤ W.width := by
    rw [cells i hi]
    exact wide _ (List.getElem_mem hi)
  apply (restore_runs loadOK high next room fit).result
  rintro v same ⟨out, base'⟩
  refine ⟨?_, base', b, result, same⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact (out i hi).trans (cells i hi)

/-- Both directions have a tight library window even when the caller
has supplied no data bound. The footprint applies to all actual writes. -/
theorem runs (d : Direction) (ok : Valid h rs) (high : 258 ≤ p)
    (ptr : m h.val = (p : ℤ)) :
    let W := window p rs.length (width d p rs m)
    Runs W (text d h rs) m (3*rs.length) (writes d h p rs)
      (fun u => Ordered d p rs m u ∧ u h.val = (p : ℤ)) ∧
    PrefixIn (text d h rs) m (3*rs.length) (writes d h p rs) := by
  intro W
  obtain ⟨_, path, post⟩ := exact_run (W := W) ok high ptr le_rfl (fits_width d p rs m)
  exact ⟨path.runs post, path.writes⟩

/-- All observations concern the same witness and hence the same clock. -/
theorem Return.control (q : Return H d h p rs w s t) :
    Runs (window p rs.length w) (text d h rs) s.mem (3*rs.length) (writes d h p rs)
      (fun u => u = t.mem) ∧
    run H (3*rs.length) s = PMF.pure t ∧ t.pc = s.pc + 3*rs.length ∧
    t.halted = false ∧ t.mem h.val = (p : ℤ) ∧ Ordered d p rs s.mem t.mem ∧
    t.time = s.time + bill d h rs s.mem ∧
    t.time ≤ s.time + rs.length * (56 + 2 * addressBits p + w) ∧
    PrefixIn (text d h rs) s.mem (3*rs.length) (writes d h p rs) ∧
    WritePrefix H s (3*rs.length) (writes d h p rs) ∧
    SameOutside (writes d h p rs) s.mem t.mem ∧
    ∀ j ≤ 3*rs.length, ∀ z ∈ (run H j s).support,
      z.mem h.val = (p : ℤ) ∧ SameOutside (writes d h p rs) s.mem z.mem :=
  ⟨q.library, q.run_eq, q.next, q.live, q.pointer, q.ordered, q.clock, q.linear_time,
    q.written, q.prefix_writes, q.frame,
    fun _ hj _ seen => ⟨q.prefix_pointer hj seen, q.prefix_frame hj seen⟩⟩

/-- Arbitrary placement, contents and entry clock. Both directions return
a live machine with the caller's pointer unchanged and an exact suffix law. -/
theorem physical (ok : Valid h rs) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc (image d h rs)) :
    let w := width d p rs s.mem
    ∃ t, Return H d h p rs w s t ∧
      (∀ j, j < 258 → j ≠ (scratch h).val → j ∉ registers rs → t.mem j = s.mem j) ∧
      (∀ j, 258 ≤ j → j < p ∨ p+rs.length ≤ j → t.mem j = s.mem j) ∧
      t.time ≤ s.time + rs.length * (56 + 2 * addressBits p + w) ∧
      ∀ k, run H (3*rs.length + k) s = run H k t := by
  intro w
  obtain ⟨t, q⟩ := placed ok high ptr (fits_width d p rs s.mem) live pl
  exact ⟨t, q, fun _ => q.low, fun _ => q.outside, q.linear_time, q.resume⟩

#print axioms saveText
#print axioms restoreText
#print axioms saveCode
#print axioms restoreCode
#print axioms surround
#print axioms mainSave
#print axioms mainRestore
#print axioms mainSaveCode
#print axioms mainRestoreCode
#print axioms fixed
#print axioms image_length
#print axioms saved_iff
#print axioms reloaded_iff
#print axioms save_runs
#print axioms restore_runs
#print axioms surround_runs
#print axioms surround_size
#print axioms runs
#print axioms save_placed
#print axioms restore_placed
#print axioms physical
#print axioms Return.control
#print axioms Return.exact_time
#print axioms Return.store_at
#print axioms Return.load_at
#print axioms sandwich
#print axioms sandwich_pure
#print axioms sandwich_support
#print axioms Sandwich.linear_time
#print axioms main_images
#print axioms main_save_placed
#print axioms main_restore_placed
#print axioms main_sandwich
#print axioms Return.main_prefix
#print axioms Boundary.empty
#print axioms Boundary.clobber
#print axioms Boundary.linked

end CVPRelease.Spill
