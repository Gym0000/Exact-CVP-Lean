import ExactCVP.ReleaseDecodeSVP
import ExactCVP.ReleaseDecodeAccess

/-!
# Executable guest and host texts for physical boundary cases

The guest writes a list of signed literals, then halts. The host enters
at PC 3 with a nonzero clock. A random instruction follows the return.
The three arrays abut, and the destination ends exactly at the bank.
-/

namespace CVPRelease.Decode.Boundary

open Guest CVPRelease.Flow Simulation ShortBits
open LinftySVP.Algorithm (Program Memory State run step execute run_one run_add run_halted
  init loadBits loadBits_bit loadBits_header constState step_const step_halt)
open scoped ENNReal

/-- These are ordinary RAM programs, including for malformed replies. -/
def writer (a : ℕ) : List ℤ → Program
  | [] => [.halt]
  | w :: ws => .const a w :: writer (a+1) ws

def guest (ws : List ℤ) : Program := writer 0 ws

def host (ws : List ℤ) : Program :=
  [.halt, .halt, .halt] ++ code 3 (guest ws) ++ [.randBit 30, .halt]

def out (x : List Bool) := 259 + x.length
def dst (x : List Bool) := out x + 1 + cap x.length
def bank (x : List Bool) := dst x + cap x.length

/-- Arbitrary dirt even at the code's temporary and result cells. -/
noncomputable def word (x : List Bool) (dirty : ℕ → ℤ) (a : ℕ) : ℤ :=
  if a = 12 then 2
  else if a = 13 then dst x
  else if a = 216 then out x
  else if a = 220 then bank x
  else if a = 228 then 258
  else if 258 ≤ a ∧ a < out x then loadBits x (a-258)
  else dirty a

noncomputable def initial (x : List Bool) (dirty : ℕ → ℤ) : Memory :=
  Finsupp.onFinset (Finset.range (bank x)) (fun a => if a < bank x then word x dirty a else 0)
    (by intro a ha; rw [Finset.mem_range]; by_contra h; simp [h] at ha)

noncomputable def start (x : List Bool) (dirty : ℕ → ℤ) : State :=
  { init (initial x dirty) with pc := 3, time := 73 }

variable {P : Program} {s : State} {a : ℕ} {x : List Bool} {ws : List ℤ}
  {dirty : ℕ → ℤ} {g : Memory} {y : Exit Mark}

theorem initial_low (ha : a < bank x) : (start x dirty).mem a = word x dirty a := by
  change initial x dirty a = _
  simp [initial, ha]

theorem source (len : 2 ≤ x.length) (dirty : ℕ → ℤ) :
    Start (bank x) 258 (out x) (dst x) 2 (start x dirty) x := by
  have bound : 259+x.length < bank x := by unfold bank dst out; omega
  have regs (a : ℕ) (ha : a ≤ 258) : (start x dirty).mem a = word x dirty a :=
    initial_low (by omega)
  have header : (start x dirty).mem 258 = (x.length : ℤ) := by
    rw [regs _ le_rfl]
    simp [word, out]
    omega
  have tags : Pilot.B.Tagged (start x dirty).mem (258+1) x := by
    intro i
    have inBuf : 258+1+i.val < out x := by unfold out; omega
    rw [initial_low (by omega)]
    have same : 258+1+i.val-258 = 1+i.val := by omega
    simp [word, inBuf, same, show 258 ≤ 258+1+i.val by omega,
      show 258+1+i.val ≠ 12 by omega, show 258+1+i.val ≠ 13 by omega,
      show 258+1+i.val ≠ 216 by omega, show 258+1+i.val ≠ 220 by omega,
      show 258+1+i.val ≠ 228 by omega, loadBits_bit, Pilot.B.tag]
  have clean : Clean (bank x) (start x dirty).mem := by
    intro i hi
    change initial x dirty i = 0
    simp [initial, Nat.not_lt.mpr hi]
  refine ⟨⟨⟨rfl, le_rfl, ?_, ?_, by omega, by decide, by omega, header, tags, clean⟩,
    ?_, le_rfl, Nat.le_add_right ..⟩, le_rfl, by decide, len, ?_, ?_, le_rfl, le_rfl⟩
  all_goals rw [regs _ (by decide)]; rfl

def Resident (a : ℕ) (ws : List ℤ) (m : Memory) : Prop :=
  ∀ i, (hi : i < ws.length) → m (a+i) = ws[i]

theorem write_run (live : s.halted = false) (pl : Placed P s.pc (writer a ws)) :
    ∃ t, run P (ws.length+1) s = PMF.pure t ∧ t.halted = true ∧
      Resident a ws t.mem ∧ ∀ i < a, t.mem i = s.mem i := by
  induction ws generalizing a s with
  | nil =>
    have hit : P[s.pc]? = some .halt := pl 0 (by rw [writer]; decide)
    exact ⟨_, (run_one P s).trans (step_halt _ _ live hit), rfl,
      by intro i hi; simp at hi, fun _ _ => rfl⟩
  | cons w ws ih =>
    let u := constState s a w
    have hit : P[s.pc]? = some (.const a w) := pl 0 (by rw [writer]; simp)
    have next : Placed P u.pc (writer (a+1) ws) := by
      intro i hi
      change P[s.pc+1+i]? = _
      rw [Nat.add_assoc, Nat.add_comm 1 i, pl _ (by rw [writer]; simp [hi])]
      rw [writer]
      rfl
    obtain ⟨t, path, stop, values, frame⟩ := ih (s := u) rfl next
    refine ⟨t, ?_, stop, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_comm _ 1, run_add, run_one, step_const _ _ _ _ live hit,
        PMF.pure_bind]
      exact path
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, frame _ (by omega)]
        change s.mem.update a w a = w
        simp
      | succ i =>
        rw [List.getElem_cons_succ, show a+(i+1) = a+1+i by omega]
        exact values i (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      rw [frame _ (by omega)]
      change s.mem.update a w i = _
      simp [hi.ne]

theorem writer_trial (x : List Bool) (ws : List ℤ) :
    ∃ T, Spec.Trial (guest ws) x T (fun _ => True) (fun _ => True) ∧
      ∀ t ∈ (execute (guest ws) x (T+1)).support, Resident 0 ws t.mem := by
  have pl : Placed (guest ws) (init (loadBits x)).pc (writer 0 ws) := by
    intro i _
    change (writer 0 ws)[0+i]? = _
    rw [zero_add]
  obtain ⟨t, path, stop, data, _⟩ := write_run rfl pl
  let T := ws.length + t.time + t.peak
  have law : execute (guest ws) x (T+1) = PMF.pure t := by
    change run (guest ws) _ (init (loadBits x)) = _
    rw [show T+1 = ws.length+1+(t.time+t.peak) by unfold T; omega,
      run_add, path, PMF.pure_bind, run_halted _ _ _ stop]
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rw [law, PMF.mem_support_pure_iff] at hu
    subst u
    exact ⟨stop, by unfold T; omega, by unfold T; omega, trivial⟩
  · have full : (execute (guest ws) x (T+1)).toOuterMeasure {s | True} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (by intro u _; trivial)
    rw [full, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  · intro u hu
    rw [law, PMF.mem_support_pure_iff] at hu
    exact hu.symm ▸ data

/-- The test runs the entire installed call. In particular, the random
continuation has not touched the caller's live cell 30. -/
structure Case (x : List Bool) (ws : List ℤ) (dirty : ℕ → ℤ) (y : Exit Mark) : Prop where
  law : ∃ T ν, Run (host ws) (guest ws) (bank x) 258 (out x) (dst x) 2
    (start x dirty) x T ν ∧ y ∈ ν.support
  guestWords : Resident 0 ws y.value.guest.mem
  caller : y.state.mem 30 = dirty 30
  successor : (host ws)[y.state.pc]? = some (.randBit 30)
  clean : Clean (bank x) y.state.mem
  expected : y.state.mem 12 = 2
  destination : y.state.mem 13 = ↑(dst x)

theorem execute_case (len : 2 ≤ x.length) (ws : List ℤ) (dirty : ℕ → ℤ) :
    ∃ y, Case x ws dirty y := by
  have st := source len dirty
  have pl : Placed (host ws) (start x dirty).pc (code (start x dirty).pc (guest ws)) :=
    placed_code [.halt, .halt, .halt] _ [.randBit 30, .halt]
  obtain ⟨T, trial, resident⟩ := writer_trial x ws
  obtain ⟨ν, r⟩ := call pl st trial
  obtain ⟨y, hy⟩ := ν.support_nonempty
  have ret := r.valid y hy
  have mem : result y ∈ (execute (guest ws) x (T+1)).support := by
    rw [← r.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  obtain ⟨_, _, res⟩ := ret.result
  have bound : 259+x.length < bank x := by unfold bank dst out; omega
  refine ⟨y, ⟨T, ν, r, hy⟩, resident _ mem, ?_, ?_, ret.clean, res.expected, res.destination⟩
  · rw [ret.frame 30 (by omega) (by decide) (by decide) (by decide) (by decide)
      (.inl (by unfold out; omega)) (.inl (by unfold dst out; omega)), initial_low (by omega)]
    rfl
  · let front : Program := [.halt, .halt, .halt] ++ code 3 (guest ws)
    have eq : y.state.pc = front.length := by
      rw [ret.next]
      change 3 + (115 + 16 * (guest ws).length) = _
      rw [show front.length = 3 + (code 3 (guest ws)).length from List.length_append,
        code_length]
    change (front ++ [.randBit 30, .halt])[y.state.pc]? = _
    rw [eq, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

#print axioms writer
#print axioms guest
#print axioms host
#print axioms writer_trial
#print axioms execute_case

end CVPRelease.Decode.Boundary
