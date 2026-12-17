import ExactCVP.ReleaseTagsCost

/-!
# Placed physical gate

The raw interface needs only the actual length and payload, a bit in 224,
and address bounds. The exported interface derives these from the signed
export result, retaining that result at every prefix of the scan.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State bits addressBits space run run_add WellFormed
  peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib.Compose

variable {P : Program} {s t v : State} {F out pc cap j n : ℕ} {g m u : Memory}

/-- A frame for all prefixes, including the full output view, caller data,
the original authorization, and any clean bank on entry. -/
structure Preserved (F out : ℕ) (m u : Memory) : Prop where
  same : SameOutside writes m u
  frame : Frame F m u
  below : ∀ i < 225, u i = m i
  above : ∀ i ≥ 236, u i = m i
  view : Export.view out u = Export.view out m
  clean : Clean F m → Clean F u

theorem preserved (low : 240 ≤ out) (room : out ≤ F) (same : SameOutside writes m u) :
    Preserved F out m u := by
  have away (i : ℕ) (h : i < 225 ∨ 236 ≤ i) : u i = m i :=
    same i (by rw [writes, Finset.mem_Icc]; omega)
  refine ⟨same, fun i _ hi => away i (by omega), fun i h => away i (.inl h),
    fun i h => away i (.inr h), ?_, fun cl i hi => (away i (by omega)).trans (cl i hi)⟩
  ext i
  exact away (out+i) (by omega)

theorem Preserved.result (h : Preserved F out m u) (low : 240 ≤ out)
    (r : Export.Result out cap j g m) : Export.Result out cap j g u :=
  ⟨(h.below _ (by decide)).trans r.status, (h.above _ (by omega)).trans r.header,
    fun i hi => (h.above _ (by omega)).trans (r.payload i hi)⟩

/-- The path contains the actual pure run, live exit, exact time,
write prefix, and ordered memory visits of the surrounding machine. -/
structure Raw (P : Program) (F out pc n : ℕ) (g : Memory) (s t : State) : Prop where
  entry : s.pc = pc
  entryLive : s.halted = false
  placement : Placed P pc (code pc)
  path : Export.Trip out P s t (steps n) (bill out pc n g (s.mem 224)) writes
    (out :: cells out n)
  stop : t.pc = pc + (code pc).length
  buffer : Buffer out n g s.mem
  room : out+n ≤ F
  header : s.mem out = (n : ℤ)
  auth : IsBit (s.mem 224)
  report : Reports (t.mem 225) (Accepts g n (s.mem 224))
  ptr : t.mem 226 = ↑(out+2 : ℕ)
  len : t.mem 227 = (n : ℤ) - 1
  saved : Preserved F out s.mem t.mem
  time : t.time ≤ s.time + budget F pc n g
  fuel : steps n ≤ budget F pc n g

/-- A raw, physically placed stream. In particular this also handles a
nonempty stream with no authorization, or a header unrelated to g 0. -/
theorem run_raw (live : s.halted = false) (start : s.pc = pc) (pl : Placed P pc (code pc))
    (dst : s.mem 216 = (out : ℤ)) (low : 240 ≤ out) (room : out+n ≤ F)
    (header : s.mem out = (n : ℤ)) (payload : Export.Payload out n g s.mem)
    (auth : IsBit (s.mem 224)) : ∃ t, Raw P F out pc n g s t := by
  have buf : Buffer out n g s.mem := ⟨low, dst, payload⟩
  obtain ⟨t, path, stop, report, ptr, len⟩ := run_physical pl live start buf header auth
  exact ⟨t, start, live, pl, path, stop, buf, room, header, auth, report, ptr, len,
    preserved low (by omega) path.frame,
    path.time.le.trans (Nat.add_le_add_left (bill_bounds room auth pc g).2.2 _), steps_le ..⟩

namespace Raw

theorem live (r : Raw P F out pc n g s t) : t.halted = false := r.path.live

theorem bit (r : Raw P F out pc n g s t) : t.mem 225 = 0 ∨ t.mem 225 = 1 := r.report.1

theorem accept_iff (r : Raw P F out pc n g s t) :
    t.mem 225 = 1 ↔ s.mem 224 = 1 ∧ 0 < n ∧ g 1 = 2 ∧
      ∀ i < n, g (i+1) = 1 ∨ g (i+1) = 2 := r.report.2

theorem prefix_frame (r : Raw P F out pc n g s t) (k : ℕ) (hk : k ≤ steps n)
    (v : State) (hv : v ∈ (run P k s).support) : Preserved F out s.mem v.mem :=
  preserved r.buffer.low ((Nat.le_add_right out n).trans r.room) (r.path.writes.frame k hk v hv)

theorem continue_run (r : Raw P F out pc n g s t) (k : ℕ) :
    run P (steps n + k) s = run P k t := by
  rw [run_add, r.path.run_eq, PMF.pure_bind]

theorem well_peak (r : Raw P F out pc n g s t) (well : WellFormed s) :
    WellFormed t ∧ t.peak ≤ s.peak + 2 * budget F pc n g := by
  have member : t ∈ (run P (steps n) s).support := by rw [r.path.run_eq, PMF.mem_support_pure_iff]
  have peak := peak_le_initial_plus_twice_elapsed P _ s t well member
  have := r.time
  exact ⟨Export.well_after well member, by omega⟩

/-- This is an occurrence trace of the fetched instructions, including
accesses to sparse zeros. The widths are measured in the initial memory. -/
theorem exact_scan (r : Raw P F out pc n g s t) :
    let xs := cells out n
    let widths := (xs.map fun i => bits (s.mem i)).sum
    Export.Visits out P s t (13+10*n) (out :: xs) ∧ (out :: xs).Nodup ∧
    (∀ i, i ∈ xs ↔ out < i ∧ i ≤ out+n) ∧
    widths = Export.payloadBits n g ∧ bits (g 0) + widths ≤ space g ∧
    s.time + 3 * widths ≤ t.time ∧
    t.time ≤ s.time + 275 * ((1+n) * Export.scale F pc) + 6 * widths := by
  intro xs widths
  have eq : widths = Export.payloadBits n g := cells_width r.buffer
  obtain ⟨lower, upper, _⟩ := bill_bounds r.room r.auth pc g
  rw [eq, ← steps_eq, r.path.time]
  exact ⟨r.path.visits, cells_nodup .., fun _ => mem_cells, rfl,
    Export.read_bits_le_space .., by omega, by omega⟩

theorem success (r : Raw P F out pc n g s t) (ok : t.mem 225 = 1) :
    s.mem 224 = 1 ∧ 0 < n ∧ g 1 = 2 ∧ AllTags g n ∧
    t.mem 226 = ↑(out+2 : ℕ) ∧ t.mem 227 = ↑(n-1 : ℕ) := by
  obtain ⟨auth, pos, mark, tags⟩ := r.report.2.mp ok
  exact ⟨auth, pos, mark, tags, r.ptr, r.len.trans (by omega)⟩

theorem reject (r : Raw P F out pc n g s t) (bad : ¬Accepts g n (s.mem 224)) :
    t.mem 225 = 0 :=
  r.report.1.resolve_right (mt r.report.2.mp bad)

theorem invalid (r : Raw P F out pc n g s t) {i : ℕ} (hi : i < n)
    (bad : ¬IsTag (g (i+1))) : t.mem 225 = 0 :=
  r.reject fun h => bad (h.2.2.2 i hi)

theorem unmarked (r : Raw P F out pc n g s t) (h : g 1 ≠ 2) : t.mem 225 = 0 :=
  r.reject fun ok => h ok.2.2.1

theorem empty (r : Raw P F out pc 0 g s t) : t.mem 225 = 0 :=
  r.reject fun ok => (Nat.lt_irrefl 0) ok.2.1

theorem unauthorized (r : Raw P F out pc n g s t) (h : s.mem 224 ≠ 1) : t.mem 225 = 0 :=
  r.reject fun ok => h ok.1

end Raw

/-- The actual count is zero for any bad header and otherwise is the
guest header, with no condition on any tag. -/
def count (cap j : ℕ) (g : Memory) := Export.copied cap j (g 0)

structure Returned (P : Program) (F out pc cap j : ℕ) (g : Memory) (s t : State) : Prop
    extends Raw P F out pc (count cap j g) g s t where
  initial : Export.Result out cap j g s.mem
  result : Export.Result out cap j g t.mem
  base : t.mem 220 = (F : ℤ)
  dst : t.mem 216 = (out : ℤ)
  limit : t.mem 217 = (cap : ℤ)
  fits : out+1+cap ≤ F
  clean : Clean F t.mem

/-- Stand-alone gate following the arbitrary exporter. There is no
journal image, guest format, scratch, entry clock or peak premise. -/
theorem run_tags (live : s.halted = false) (start : s.pc = pc) (pl : Placed P pc (code pc))
    (base : s.mem 220 = (F : ℤ)) (dst : s.mem 216 = (out : ℤ))
    (limit : s.mem 217 = (cap : ℤ)) (low : 240 ≤ out) (room : out+1+cap ≤ F)
    (r : Export.Result out cap j g s.mem) (cl : Clean F s.mem) :
    ∃ t, Returned P F out pc cap j g s t := by
  have le := (Export.copied_le cap j (g 0)).trans (min_le_left ..)
  have bit : IsBit (s.mem 224) := by rw [r.status]; split <;> simp [IsBit]
  obtain ⟨t, raw⟩ := run_raw (F := F) live start pl dst low (by omega) r.header r.payload bit
  have saved := raw.saved
  exact ⟨t, raw, r, saved.result low r, (saved.below _ (by decide)).trans base,
    (saved.below _ (by decide)).trans dst, (saved.below _ (by decide)).trans limit,
    room, saved.clean cl⟩

namespace Returned

theorem prefix_frame (r : Returned P F out pc cap j g s t) (k : ℕ) (hk : k ≤ steps (count cap j g))
    (v : State) (hv : v ∈ (run P k s).support) :
    Preserved F out s.mem v.mem ∧ Export.Result out cap j g v.mem ∧ Clean F v.mem ∧
    v.mem 216 = (out : ℤ) ∧ v.mem 217 = (cap : ℤ) ∧ v.mem 220 = (F : ℤ) := by
  have fr := r.toRaw.prefix_frame k hk v hv
  have low := r.buffer.low
  have room := r.fits
  have cl : Clean F s.mem := fun i hi => (r.saved.above i (by omega)).symm.trans (r.clean i hi)
  exact ⟨fr, fr.result low r.initial, fr.clean cl,
    (fr.below _ (by decide)).trans r.buffer.dst,
    (fr.below _ (by decide)).trans ((r.saved.below _ (by decide)).symm.trans r.limit),
    (fr.below _ (by decide)).trans ((r.saved.below _ (by decide)).symm.trans r.base)⟩

/-- Even including the exported header, the original sparse guest
space pays for all widths in the actual high-address trace. -/
theorem trace_space (r : Returned P F out pc cap j g s t) :
    ((out :: cells out (count cap j g)).map fun i => bits (s.mem i)).sum ≤ space g := by
  rw [List.map_cons, List.sum_cons, cells_width r.buffer, r.header]
  refine le_trans (Nat.add_le_add_right ?_ _) (Export.read_bits_le_space ..)
  unfold count Export.copied
  split
  · next ok => rw [Int.toNat_of_nonneg ok.1]
  · exact Nat.zero_le _

theorem bad_header (r : Returned P F out pc cap j g s t) (h : ¬Export.Valid cap j (g 0)) :
    t.mem 225 = 0 ∧ Export.Visits out P s t 13 [out] := by
  have eq : count cap j g = 0 := ite_eq_right h
  have raw := r.toRaw
  rw [eq] at raw
  exact ⟨raw.empty, raw.path.visits⟩

end Returned

#print axioms run_raw
#print axioms run_tags
#print axioms Raw.exact_scan
#print axioms Raw.well_peak
#print axioms Raw.continue_run
#print axioms Returned.bad_header
#print axioms Returned.prefix_frame

end CVPRelease.Tags
