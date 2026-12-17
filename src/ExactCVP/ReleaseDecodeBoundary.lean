import ExactCVP.ReleaseDecodeFixtures
import ExactCVP.ReleaseDecodeStores

/-!
# Physical boundary tests

Every case below has an actual guest, install, simulation, export, cleanup,
gate, setup, dynamic scan, rank test, and arbitrary prior scratch contents.
The suffix starts after the gate, so its access guarantee excludes the
necessary bounded copy and validation reads themselves.
-/

namespace CVPRelease.Decode.Boundary

open Guest CVPRelease.Flow Simulation ShortBits
open LinftySVP.Algorithm (Memory State run loadBits loadBits_header loadBits_bit)
open LinftySVP.Layered (AtSteps memoryAddresses)
open CVPBase.Encoding (Signed pack Truncated)
open Spec (Stores)

variable {x bs tail : List Bool} {ws : List ℤ} {g : Memory} {y : Exit Mark}
  {dirty : ℕ → ℤ} {fs : List Signed}

def tagged (bs : List Bool) : List ℤ := (bs.length : ℤ) :: bs.map Pilot.B.tag

theorem stored (h : Resident 0 (tagged bs) g) : Stores g bs := by
  have head : g 0 = (bs.length : ℤ) := h 0 (by simp [tagged])
  apply (Tags.stores_congr (u := loadBits bs) (head.trans (loadBits_header bs).symm) ?_).mpr
    (Wire.stores_loadBits bs)
  intro i hi
  rw [loadBits_header, Int.toNat_natCast] at hi
  have word := h (i+1) (by simpa [tagged])
  simp only [Nat.zero_add, tagged, List.getElem_cons_succ, List.getElem_map] at word
  exact (congrArg (fun a => g a) (Nat.add_comm 1 i)).trans
    (word.trans (loadBits_bit bs ⟨i, hi⟩).symm)

theorem Case.framed (c : Case x (tagged (true :: bs)) dirty y)
    (fit : (true :: bs).length ≤ cap x.length) (fr : Parse.Framing bs fs tail) :
    Result 2 (cap x.length) (out x) (dst x) y.value.guest.mem fs tail y.state.mem := by
  obtain ⟨T, ν, r, hy⟩ := c.law
  obtain ⟨gs, rest, result⟩ := (r.valid y hy).result
  have same := result.parsed.split
  rw [stream_eq (stored c.guestWords) fit] at same
  obtain ⟨rfl, rfl⟩ := same.unique fr
  exact result

/-- The capacity is nine. The first field spells minus one with a
redundant leading zero. The second is negative zero with no digits. -/
def small : List Bool := [false, false, false]

def redundant : List Bool := [true, true, false, false, true, true, false, true]

theorem full_capacity (dirty : ℕ → ℤ) :
    ∃ y, Case small (tagged (true :: redundant)) dirty y ∧
      y.state.mem 2 = 1 ∧ y.state.mem 11 = 2 ∧
      y.state.mem (dst small) = -1 ∧ y.state.mem (dst small+1) = 0 ∧
      y.state.mem (dst small+2) = dirty (dst small+2) ∧ y.state.mem 1 = ↑(dst small) := by
  let records : List Signed := [⟨[false, true], true⟩, ⟨[], true⟩]
  have fr : Parse.Framing redundant records [] := ⟨rfl, Or.inl rfl⟩
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) (tagged (true :: redundant)) dirty
  have result := c.framed (by decide) fr
  have count : y.state.mem 11 = 2 := result.parsed.count
  obtain ⟨_, _, r, hy⟩ := c.law
  have frame := (r.valid y hy).frame (dst small + 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [count]; decide)
  rw [initial_low (by decide)] at frame
  have pos := result.parsed.endPos
  rw [stream_eq (stored c.guestWords) (by decide : (true :: redundant).length ≤ cap small.length)]
    at pos
  exact ⟨y, c, result.flag, count, (result.parsed.field 0 (by decide)).1,
    (result.parsed.field 1 (by decide)).1, frame, pos⟩

/-- A third sign is missing. The first two complete records do not
suffice for acceptance, and the unused third cell keeps its old value. -/
theorem truncated (dirty : ℕ → ℤ) :
    let bits := [true, false, false, false, true, false]
    ∃ y, Case small (tagged bits) dirty y ∧ y.state.mem 225 = 1 ∧
      y.state.mem 11 = 2 ∧ y.state.mem 9 = 0 ∧ y.state.mem 2 = 0 ∧
      y.state.mem (dst small+2) = dirty (dst small+2) := by
  intro bits
  let records : List Signed := [⟨[], false⟩, ⟨[], true⟩]
  have short : Truncated [false] := ⟨by simp, 0, [false], rfl, by simp, by simp⟩
  have fr : Parse.Framing [false, false, false, true, false] records [false] :=
    ⟨rfl, Or.inr short⟩
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) (tagged bits) dirty
  have res := c.framed (by decide) fr
  have count : y.state.mem 11 = 2 := res.parsed.count
  obtain ⟨_, _, r, hy⟩ := c.law
  have frame := (r.valid y hy).frame (dst small + 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [count]; decide)
  rw [initial_low (by decide)] at frame
  exact ⟨y, c, res.gate.mpr (marked_iff.mpr ⟨_, stored c.guestWords, by decide⟩),
    count, res.parsed.flag, res.flag, frame⟩

/-- A complete stream of one zero, with a true marker, fails the
physical rank check for two columns. -/
theorem wrong_rank (dirty : ℕ → ℤ) :
    ∃ y, Case small (tagged [true, false, false]) dirty y ∧
      y.state.mem 225 = 1 ∧ y.state.mem 9 = 1 ∧ y.state.mem 11 = 1 ∧
      y.state.mem 2 = 0 ∧ y.state.mem (dst small) = 0 := by
  have fr : Parse.Framing [false, false] [⟨[], false⟩] [] := ⟨rfl, Or.inl rfl⟩
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) (tagged [true, false, false]) dirty
  have res := c.framed (by decide) fr
  exact ⟨y, c, res.gate.mpr (marked_iff.mpr ⟨_, stored c.guestWords, by decide⟩),
    res.parsed.flag, res.parsed.count, res.flag, (res.parsed.field 0 (by decide)).1⟩

/-- Scanning does not stop as soon as the expected rank is reached.
The extra complete word is physically committed and the reply rejected. -/
theorem excess (dirty : ℕ → ℤ) :
    let bits := [true, false, false, false, false, false, true]
    ∃ y, Case small (tagged bits) dirty y ∧ y.state.mem 9 = 1 ∧
      y.state.mem 11 = 3 ∧ y.state.mem 2 = 0 ∧ y.state.mem (dst small+2) = 0 ∧
      Stored (host (tagged bits)) (start small dirty) y.ticks (dst small+2) 0 := by
  intro bits
  let records : List Signed := [⟨[], false⟩, ⟨[], false⟩, ⟨[], true⟩]
  have fr : Parse.Framing [false, false, false, false, false, true] records [] :=
    ⟨rfl, Or.inl rfl⟩
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) (tagged bits) dirty
  have res := c.framed (by decide) fr
  have num : y.state.mem 11 = 3 := res.parsed.count
  have zero : y.state.mem (dst small+2) = 0 := (res.parsed.field 2 (by decide)).1
  obtain ⟨_, _, r, hy⟩ := c.law
  obtain ⟨l, lt, u, hu, live, hit, addr, val, _⟩ :=
    r.store_on_path hy 2 (by rw [num]; decide)
  exact ⟨y, c, res.parsed.flag, num, res.flag, zero,
    l, lt, u, hu, live, hit, addr, val.trans zero⟩

/-- A good marker alone enters the parser with a zero count. -/
theorem marker_only (dirty : ℕ → ℤ) :
    ∃ y, Case small (tagged [true]) dirty y ∧ y.state.mem 225 = 1 ∧
      y.state.mem 9 = 1 ∧ y.state.mem 11 = 0 ∧ y.state.mem 2 = 0 := by
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) (tagged [true]) dirty
  have res := c.framed (by decide) (show Parse.Framing [] [] [] from ⟨rfl, Or.inl rfl⟩)
  exact ⟨y, c, res.gate.mpr (marked_iff.mpr ⟨_, stored c.guestWords, by decide⟩),
    res.parsed.flag, res.parsed.count, res.flag⟩

/-- On a failed gate the entire suffix executes without touching the
buffer or table. The first destination may contain any signed word. -/
def Skipped (ws : List ℤ) (dirty : ℕ → ℤ) (y : Exit Mark) : Prop :=
  y.state.mem 225 = 0 ∧ y.state.mem 2 = 0 ∧ y.state.mem 11 = 0 ∧
  y.state.mem (dst small) = dirty (dst small) ∧
  ∃ (s : State) (j : ℕ), j ≤ 18 ∧ run (host ws) j s = PMF.pure y.state ∧
    s.pc = entry 3 (guest ws).length ∧
    AtSteps (host ws) j s (fun m i => ∀ a ∈ memoryAddresses m i, a < 257)

theorem Case.skipped (c : Case small ws dirty y)
    (bad : marked (cap small.length) y.value.guest.mem ≠ true) :
    Skipped ws dirty y := by
  obtain ⟨_, _, r, hy⟩ := c.law
  obtain ⟨_, gate, link⟩ := r.linked
  obtain ⟨z, hz, _, fs, tail, j, suffix, _⟩ := link y hy
  have reject := suffix.source.bit.resolve_right (mt suffix.source.gate.mp bad)
  obtain ⟨_, _, _, fuel, fail, count, _, _, touches⟩ := suffix.failed_gate reject
  have frame := (r.valid y hy).frame (dst small) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [count]; decide)
  rw [initial_low (by decide)] at frame
  exact ⟨(suffix.frame 225 (by rw [Parse.Dynamic.mem_domain]; unfold dst out; omega)).trans reject,
    fail, count, frame, z.state, j, fuel, suffix.law, (gate.valid z hz).next, touches⟩

theorem bad_header (dirty : ℕ → ℤ) (w : ℤ) (h : w ≤ 0 ∨ 9 < w) :
    ∃ y, Case small [w] dirty y ∧ Skipped [w] dirty y := by
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) [w] dirty
  have hd : y.value.guest.mem 0 = w := c.guestWords 0 (by simp)
  refine ⟨y, c, c.skipped ?_⟩
  rw [ne_eq, marked, hd, decide_eq_true_eq, show cap small.length = 9 from rfl]
  omega

theorem false_marker (dirty : ℕ → ℤ) :
    ∃ y, Case small [5, 1, 1, 1, 1, 1] dirty y ∧ Skipped [5, 1, 1, 1, 1, 1] dirty y := by
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) [5, 1, 1, 1, 1, 1] dirty
  have marker : y.value.guest.mem 1 = 1 := c.guestWords 1 (by decide)
  refine ⟨y, c, c.skipped ?_⟩
  rw [ne_eq, marked, decide_eq_true_eq, marker]
  omega

/-- No upper bound on the signed junk word. The surrounding cells would
spell a successful two-field reply if the word were a valid tag. -/
theorem junk (dirty : ℕ → ℤ) (w : ℤ) (bad : w ≤ 0 ∨ 3 ≤ w) :
    ∃ y, Case small [5, 2, 1, w, 1, 1] dirty y ∧ Skipped [5, 2, 1, w, 1, 1] dirty y := by
  obtain ⟨y, c⟩ := execute_case (x := small) (by decide) [5, 2, 1, w, 1, 1] dirty
  have hd : y.value.guest.mem 0 = 5 := c.guestWords 0 (by simp)
  have word : y.value.guest.mem 3 = w := c.guestWords 3 (by simp)
  refine ⟨y, c, c.skipped ?_⟩
  rw [ne_eq, marked, decide_eq_true_eq]
  intro good
  have tag := good.2.2.2 ⟨2, by rw [hd]; decide⟩
  change y.value.guest.mem 3 = 1 ∨ y.value.guest.mem 3 = 2 at tag
  omega

/-- A true SVP input and the actual shortest tuple of a two-column shear.
The literal-writer guest is only a test for this instance. -/
theorem shear (dirty : ℕ → ℤ) (k : ℕ) :
    let A : Spec.Basis 2 2 := !![1, (k : ℚ); 0, 1]
    let z : Spec.Coeff 2 := ![-(k : ℤ), 1]
    ∃ y, Case (Spec.svpBits A) (tagged (Spec.answer z)) dirty y ∧ Success A (dst (Spec.svpBits A)) y ∧
      y.state.mem (dst (Spec.svpBits A)) = -(k : ℤ) ∧
      y.state.mem (dst (Spec.svpBits A)+1) = 1 := by
  intro A z
  have indep : LinearIndependent ℚ A.col := shear_independent k
  have best : Spec.Shortest A z := shear_shortest k
  have len := rank_cost A indep
  obtain ⟨y, c⟩ := execute_case (x := Spec.svpBits A) (by omega) (tagged (Spec.answer z)) dirty
  obtain ⟨_, _, r, hy⟩ := c.law
  have store := stored c.guestWords
  have words := r.shortest indep hy store best
  exact ⟨y, c, ⟨z, store, best, words⟩, (words.2.2.2.2.2 0).1, (words.2.2.2.2.2 1).1⟩

#print axioms full_capacity
#print axioms truncated
#print axioms wrong_rank
#print axioms excess
#print axioms marker_only
#print axioms bad_header
#print axioms false_marker
#print axioms junk
#print axioms shear

end CVPRelease.Decode.Boundary
