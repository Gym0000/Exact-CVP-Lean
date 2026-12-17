import ExactCVP.ReleaseDecodeCall

/-!
# Confinement and physical fetches

An arbitrary host can contain code on both sides of the fragment.
Replaying every prefix with a halting prefix and no continuation proves
that none of those instructions can be fetched before the return.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Program State Memory Instr run run_add run_one step step_halt
  run_support_extend run_halted)
open LinftySVP.Algorithm.Structured (At bind_congr_support fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {P Q : Program} {s t v : State} {k j pc : ℕ} {m : Memory} {w : Window} {a : Text}

private def fence (pc : ℕ) (Q : Program) : Program := List.replicate pc .halt ++ Q

private theorem fence_at (pc : ℕ) (Q : Program) : At (fence pc Q) pc Q := by
  unfold fence
  simpa only [Nat.zero_add, List.length_replicate] using
    (At.self ((List.replicate pc .halt : Program) ++ Q)).right

private theorem fence_bounds (law : run (fence pc Q) j s = PMF.pure t)
    (live : t.halted = false) (early : k < j) (hv : v ∈ (run (fence pc Q) k s).support) :
    pc ≤ v.pc ∧ v.pc < pc + Q.length := by
  obtain ⟨u, hu, rest⟩ := run_support_extend _ _ _ early.le hv
  rw [law, PMF.mem_support_pure_iff] at hu
  subst u
  have vl := Export.live_before rest live
  rw [show j-k = 1+(j-k-1) by omega, run_add, run_one] at rest
  obtain ⟨x, first, last⟩ := (PMF.mem_support_bind_iff ..).mp rest
  have xl := Export.live_before last live
  constructor
  · by_contra! low
    have hit : (fence pc Q)[v.pc]? = some .halt := by
      rw [fence, List.getElem?_append_left (by simpa using low)]
      simp [low]
    rw [step_halt _ _ vl hit, PMF.mem_support_pure_iff] at first
    subst x
    contradiction
  · by_contra! high
    have miss : (fence pc Q)[v.pc]? = none :=
      List.getElem?_eq_none (by simpa [fence] using high)
    simp [step, FasterSVP.RAM.step, vl, miss] at first
    subst x
    contradiction

/-- An actual pre-return instruction comes from this exact fragment,
including when the caller places a random instruction at the successor. -/
theorem confined (path : Steps w a s.mem m j) (live : s.halted = false)
    (pl : At P s.pc (fragment ctl (lowered a) s.pc))
    (early : k < j) (hv : v ∈ (run P k s).support) :
    s.pc ≤ v.pc ∧ v.pc < s.pc + (lowered a).size := by
  let Q := fragment ctl (lowered a) s.pc
  obtain ⟨u, _, _, ul, exec⟩ := path s rfl
  have law := (exec (fence s.pc Q) live (fence_at s.pc Q) _ le_rfl).run
  have same (l : ℕ) (hl : l ≤ j) : run P l s = run (fence s.pc Q) l s := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [run_add, run_add, ih (by omega)]
      apply bind_congr_support
      intro x hx
      obtain ⟨lo, hi⟩ := fence_bounds law (ul live) hl hx
      obtain ⟨i, pos⟩ := Nat.exists_eq_add_of_le lo
      have fit : i < Q.length := by omega
      have fetch : P[x.pc]? = (fence s.pc Q)[x.pc]? := by
        rw [pos, pl _ fit, fence_at s.pc Q i fit]
      simp only [run_one, step, FasterSVP.RAM.step, fetch]
  rw [same k early.le] at hv
  simpa only [Q, LinftySVP.Algorithm.Structured.fragment_length] using
    fence_bounds law (ul live) early hv

theorem fetched {i : Instr} (path : Steps w a s.mem m j) (live : s.halted = false)
    (pl : At P s.pc (fragment ctl (lowered a) s.pc))
    (early : k < j) (hv : v ∈ (run P k s).support) (hi : P[v.pc]? = some i) :
    i ∈ fragment ctl (lowered a) s.pc := by
  obtain ⟨lo, high⟩ := confined path live pl early hv
  obtain ⟨l, pos⟩ := Nat.exists_eq_add_of_le lo
  rw [pos, pl l (by rw [LinftySVP.Algorithm.Structured.fragment_length]; omega)] at hi
  exact List.mem_of_getElem? hi

/-- Static address check. Indirect operations are treated separately
when interpreting the check on an arbitrary physical memory. -/
def localOp (i : Instr) : Bool :=
  (memoryAddresses 0 i).all (fun a => decide (a < 257)) &&
    match i with
    | .load r p => decide (r = 2 ∧ p = 1)
    | .store p r => decide (p = 7 ∧ r = 5)
    | _ => true

theorem local_image (pc : ℕ) : (image pc).all localOp = true := rfl

theorem high_access {i : Instr} (h : localOp i = true) {a : ℕ}
    (hit : a ∈ memoryAddresses m i) (high : 257 ≤ a) :
    (i = .load 2 1 ∧ a = (m 1).toNat) ∨ (i = .store 7 5 ∧ a = (m 7).toNat) := by
  obtain ⟨lo, kind⟩ := Bool.and_eq_true_iff.mp h
  have away : a ∉ memoryAddresses 0 i := fun ha =>
    (Nat.not_lt.mpr high) (of_decide_eq_true (List.all_eq_true.mp lo a ha))
  cases i with
  | load r p | store r p =>
    simp only [decide_eq_true_eq] at kind
    obtain ⟨rfl, rfl⟩ := kind
    simp [memoryAddresses] at hit
    simp
    omega
  | _ => exact (away hit).elim

theorem init_no_load {i : Instr} (h : i ∈ fragment ctl (lowered setup) pc)
    (r p : ℕ) : i ≠ .load r p := by
  rw [setup_code] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem rank_no_load {i : Instr} (h : i ∈ fragment ctl (lowered Parse.rankText) pc)
    (r p : ℕ) : i ≠ .load r p := by
  change i ∈ ([.sub 2 11 12, .mul 2 2 2, .const 3 1, .add 2 2 3, .ediv 2 9 2] : Program) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

#print axioms confined
#print axioms high_access

end CVPRelease.Decode
