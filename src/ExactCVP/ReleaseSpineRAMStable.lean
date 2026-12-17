import ExactCVP.ReleaseSpineRAMTerminal

/-! # Committed descriptors remain readable throughout all later iterations -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {n a d b j k l L F : ℕ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

def arrival (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (fs : List (Frame n)) (i : ℕ) := 2 + spent sq C p (fs.take i)

/-- Splitting just after any number of completed records yields the
smaller allowance for the rest of the physical run. -/
theorem Walk.remaining (h : Walk W a d sq s C b j p fs u v)
    (lay : Layout a d n) (cap : j+fs.length ≤ n+1) (reg : 256 < W.hi)
    (he : entry.mem = u) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered loop) entry.pc)) :
    ∀ i ≤ fs.length, ∃ header : State,
      run P (spent sq C p (fs.take i)) entry = PMF.pure header ∧
      header.pc = entry.pc ∧ header.halted = false ∧
      WritePrefix P header (loopFuel sq C p fs - spent sq C p (fs.take i))
        (writes (top d (j+i)) (fs.length-i)) := by
  have first {j p fs u v} (all : Walk W a d sq s C b j p fs u v)
      (e : State) (mem : e.mem = u) (on : e.halted = false)
      (here : At P e.pc (fragment ctl (lowered loop) e.pc)) :
      ∃ header : State, run P (spent sq C p (fs.take 0)) e = PMF.pure header ∧
        header.pc = e.pc ∧ header.halted = false ∧
        WritePrefix P header (loopFuel sq C p fs - spent sq C p (fs.take 0))
          (writes (top d (j+0)) (fs.length-0)) := by
    simp only [List.take_zero, spent, Nat.sub_zero, Nat.add_zero]
    exact ⟨e, rfl, rfl, on, (all.finish lay.dest reg).path.writes P e mem on here⟩
  induction h generalizing entry with
  | @last j p f u z one stop =>
    intro i hi
    change i ≤ 1 at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact first (.last one stop) entry he live code
    obtain ⟨back, mem, visit⟩ := one.place lay (Nat.le_of_succ_le_succ cap)
      reg he live code le_rfl
    have off := (visit.last stop).1
    have here : At P back.pc (fragment ctl (lowered loop) back.pc) := by rw [visit.pc]; exact code
    have done := loop_done reg off (ctrl (top d (j+1)) 0)
    rw [loopFuel_single, List.take_of_length_le (by simp), spent, total_eq, List.map_nil,
      List.sum_nil, Nat.add_zero, Nat.add_sub_cancel_left]
    exact ⟨back, visit.span.run, visit.pc, visit.awake,
      done.writes P back rfl visit.awake here⟩
  | @more j p f g fs u z v one edge rest ih =>
    intro i hi
    cases i with
    | zero => exact first (.more one edge rest) entry he live code
    | succ i =>
      rw [List.length_cons] at cap
      obtain ⟨back, mem, visit⟩ := one.place lay (by omega) reg he live code le_rfl
      have here : At P back.pc (fragment ctl (lowered loop) back.pc) := by rw [visit.pc]; exact code
      obtain ⟨later, path, pc, awake, wr⟩ := ih (by omega) mem visit.awake here i
        (Nat.le_of_succ_le_succ hi)
      rw [spent_more, loopFuel_cons, Nat.add_sub_add_left, List.length_cons,
        Nat.succ_sub_succ_eq_sub, show j+i.succ = j+1+i by omega]
      exact ⟨later, join_run visit.span.run path, pc.trans visit.pc, awake, wr⟩

/-- The write prefix for the rest of the run protects exactly the i rows
below the returned cursor at this intermediate visit. -/
theorem Placed.remaining (e : Placed a d sq s C p P entry z L)
    (i : ℕ) (hi : i ≤ (plan sq s n).length) :
    let fs := plan sq s n
    let k := arrival sq C p fs i
    ∃ header, run P k entry = PMF.pure header ∧ header.pc = entry.pc+2 ∧
      header.halted = false ∧
      WritePrefix P header (fuel sq s C p - k) (writes (top d i) (fs.length-i)) := by
  intro fs k
  let W := workspace a d C p
  have reg : 256 < W.hi := room ..
  have atText : At P entry.pc (fragment ctl (lowered text) entry.pc) := e.here
  obtain ⟨start, mem, pc, live, go⟩ := (init_trace reg entry.mem).1.steps entry rfl
  have initRun := (go P e.live atText.first _ le_rfl).run
  have inside : At P start.pc (fragment ctl (lowered loop) start.pc) := by
    rw [pc]; exact atText.second
  obtain ⟨header, path, site, on, wr⟩ :=
    e.proof.walk.remaining e.layout (by rw [Nat.zero_add]; exact (Spine.length_plan ..).2)
      reg mem (live e.live) inside i hi
  rw [Nat.zero_add] at wr
  refine ⟨header, join_run initRun path, site.trans pc, on, ?_⟩
  unfold k arrival fuel
  rw [Nat.add_sub_add_left]
  exact wr

theorem arrival_le (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction) (i : ℕ) :
    arrival sq C p (plan sq s n) i + 3 ≤ fuel sq s C p := by
  rw [arrival, fuel, loopFuel, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (spent_le ..) 3) 2

/-- Every intermediate memory from the i-th back edge onwards already
agrees with the final answer on all i committed rows. -/
theorem Placed.stable (e : Placed a d sq s C p P entry z L)
    (i : ℕ) (hi : i ≤ (plan sq s n).length)
    (start : arrival sq C p (plan sq s n) i ≤ k) (endTime : k ≤ fuel sq s C p)
    {v : State} (hv : v ∈ (run P k entry).support) :
    (∀ r, d ≤ r → r < top d i → v.mem r = z.mem r) ∧
    Stored v.mem d p ((plan sq s n).take i) := by
  let fs := plan sq s n
  let t := arrival sq C p fs i
  obtain ⟨header, go, _, _, wr⟩ := e.remaining i hi
  have forward (m : ℕ) (hm : t ≤ m) : run P m entry = run P (m-t) header := by
    conv => lhs; rw [← Nat.add_sub_of_le hm, run_add, go, PMF.pure_bind]
  have done := e.span.run
  rw [forward _ (start.trans endTime)] at done
  rw [forward _ start] at hv
  have left := wr.frame (k-t) (Nat.sub_le_sub_right endTime t) v hv
  have right := wr.frame _ le_rfl z (by rw [done]; exact (PMF.mem_support_pure_iff ..).mpr rfl)
  have same (r : ℕ) (lo : d ≤ r) (up : r < top d i) : v.mem r = z.mem r := by
    have miss : r ∉ writes (top d i) (fs.length-i) := by
      intro hit
      rcases mem_writes.mp hit with h | h
      · have := bank_low h; have := e.layout.dest; omega
      · exact up.not_ge h.1
    exact (left r miss).trans (right r miss).symm
  refine ⟨same, ?_⟩
  intro j hj
  rw [List.getElem_take]
  have lt : j < i := by rw [List.length_take] at hj; omega
  have mem : j < (plan sq s n).length := lt.trans_le hi
  intro r
  have bound : r.val < 6 := r.isLt
  exact (same _ (by unfold top; omega) (by unfold top; omega)).trans (e.proof.output.rows j mem r)

#print axioms Walk.remaining
#print axioms Placed.remaining
#print axioms Placed.stable

end CVPRelease.SpineRAM
