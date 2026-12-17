import ExactCVP.ReleaseSVPBoostBoundary

/-!
# Reusing the physical input, output and dirty array

These executions start at PC 3 with the decoder fixture's nonzero clock.
The input, copied reply, integer table and clean guest bank all abut.
A random instruction is waiting at the return address.
-/

namespace CVPRelease.SVPBoost.Boundary

open CVPRelease.Flow
open LinftySVP.Algorithm (Program Memory execute)
open Decode.Boundary (guest tagged Resident start source bank out dst writer_trial stored)
open Spec (svpBits answer)
open ShortBits (cap)
open scoped ENNReal

def host (S : Program) := [.halt, .halt, .halt] ++ code S 2 3 ++ [.randBit 30, .halt]

abbrev input := svpBits matrix

/-- A two-call test retaining the physical segment and all support witnesses. -/
def Fixture (S : Program) (dirty : ℕ → ℤ) (T : ℕ) (μ : PMF (Exit (Shots 2))) : Prop :=
  Run (host S) S (bank input) 258 (out input) (dst input) matrix T 2 (start input dirty) μ ∧
    ∀ w ∈ μ.support, (host S)[w.state.pc]? = some (.randBit 30) ∧ w.state.mem 228 = 258

theorem two_calls (ws : List ℤ) (dirty : ℕ → ℤ) :
    ∃ T μ, Fixture (guest ws) dirty T μ ∧
      LinftySVP.Algorithm.EveryExecution (guest ws) input (T+1) T T (fun _ => True) ∧
      ∀ t ∈ (execute (guest ws) input (T+1)).support, Resident 0 ws t.mem := by
  have rank := ShortBits.rank_cost matrix independent
  have st := source (x := input) (by unfold input; omega) dirty
  have pl : Guest.Placed (host (guest ws)) (start input dirty).pc
      (code (guest ws) 2 (start input dirty).pc) :=
    placed_code [.halt, .halt, .halt] _ [.randBit 30, .halt] _
  obtain ⟨T, trial, data⟩ := writer_trial input ws
  obtain ⟨μ, r⟩ := call_total pl st trial.1
  refine ⟨T, μ, ⟨r, ?_⟩, trial.1, data⟩
  intro w hw
  have h := r.valid w hw
  refine ⟨?_, h.ready.ptr⟩
  let front : Program := [.halt, .halt, .halt] ++ code (guest ws) 2 3
  have endPC : w.state.pc = front.length := by
    unfold front
    rw [List.length_append]
    exact h.next
  change (front ++ [.randBit 30, .halt])[w.state.pc]? = _
  rw [endPC, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

variable {ws : List ℤ} {dirty : ℕ → ℤ} {T : ℕ} {μ : PMF (Exit (Shots 2))}

theorem two_observations (f : Fixture (guest ws) dirty T μ)
    (data : ∀ t ∈ (execute (guest ws) input (T+1)).support, Resident 0 ws t.mem)
    (expected : Reply 2)
    (read : ∀ g : Memory, Resident 0 ws g → Decode.reply 2 (cap input.length) g = expected)
    {w : Exit (Shots 2)} (hw : w ∈ μ.support) :
    (views w).map (readWords 2 (dst input)) = [expected, expected] := by
  rw [f.1.read_eq hw]
  have supp : replies w ∈ (tapes (guest ws) matrix T 2).support := by
    rw [← f.1.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨w, hw, rfl⟩
  obtain ⟨len, each⟩ := (tapes_support _).mp supp
  have fixed : ∀ a ∈ replies w, a = expected := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp (each a ha)
    exact read _ (data t ht)
  generalize replies w = xs at len fixed ⊢
  match xs with
  | [a, b] => rw [fixed a (by simp), fixed b (by simp)]
  | [] | [_] | _ :: _ :: _ :: _ => simp at len

/-- A true marker and exactly one complete zero word fail the rank check.
Both invocations reject, including the second one on the reused table. -/
theorem malformed_twice (dirty : ℕ → ℤ) :
    let S := guest (tagged [true, false, false])
    ∃ T μ, Fixture S dirty T μ ∧ ∀ w ∈ μ.support,
      replies w = [none, none] ∧
      List.ofFn (chooseWords matrix (by decide) (fun _ => keep) (dst input) (views w)) = [1, 0] := by
  intro S
  obtain ⟨T, μ, f, _, data⟩ := two_calls (tagged [true, false, false]) dirty
  refine ⟨T, μ, f, ?_⟩
  intro w hw
  have obs := two_observations f data none (by
    intro g hg
    have rank := ShortBits.rank_cost matrix independent
    have fr : Parse.Framing (Decode.stream (cap input.length) g)
        [⟨[], false⟩] [] := by
      rw [Decode.stream_eq (stored hg) (by
        change 3 ≤ cap (svpBits matrix).length
        unfold cap
        nlinarith)]
      exact ⟨rfl, Or.inl rfl⟩
    rw [Decode.reply_framed 2 fr]
    simp) hw
  refine ⟨(f.1.read_eq hw).symm.trans obs, ?_⟩
  rw [chooseWords, obs]
  exact empty_fallback.1

/-- Here both flags are set, but zero is discarded before comparison. -/
theorem zeros_twice (dirty : ℕ → ℤ) :
    let S := guest (tagged (answer (0 : Spec.Coeff 2)))
    ∃ T μ, Fixture S dirty T μ ∧ ∀ w ∈ μ.support,
      replies w = [some 0, some 0] ∧
      List.ofFn (chooseWords matrix (by decide) (fun _ => keep) (dst input) (views w)) = [1, 0] := by
  intro S
  obtain ⟨T, μ, f, _, data⟩ := two_calls (tagged (answer (0 : Spec.Coeff 2))) dirty
  have rank := ShortBits.rank_cost matrix independent
  have fit : (answer (0 : Spec.Coeff 2)).length ≤ cap input.length := by
    apply ShortBits.answer_length_le_cap rank
    intro j
    change 0 ≤ _
    exact Nat.zero_le _
  refine ⟨T, μ, f, ?_⟩
  intro w hw
  have obs := two_observations f data (some 0)
    (fun _ hg => Decode.reply_answer (by decide) (stored hg) fit) hw
  refine ⟨(f.1.read_eq hw).symm.trans obs, ?_⟩
  rw [chooseWords, obs]
  exact empty_fallback.1

/-- A genuine trial on this rectangular input. Each winning tuple comes
from a physical table containing the two signed words in column order. -/
theorem shortest_twice (dirty : ℕ → ℤ) :
    let S := guest (tagged (answer diff))
    ∃ T μ, Trial S matrix T ∧ Fixture S dirty T μ ∧ ∀ w ∈ μ.support,
      replies w = [some diff, some diff] ∧
      chooseWords matrix (by decide) (fun _ => keep) (dst input) (views w) = diff ∧
      ∃ e ∈ w.value, e.state.mem (dst input) = -1 ∧ e.state.mem (dst input+1) = 1 := by
  intro S
  obtain ⟨T, μ, f, bounds, data⟩ := two_calls (tagged (answer diff)) dirty
  have trial : Trial S matrix T := by
    refine ⟨bounds, ?_⟩
    have full : (execute S input (T+1)).toOuterMeasure
        {u | ∃ z, Spec.Stores u.mem (answer z) ∧ Spec.Shortest matrix z} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr fun t ht =>
        ⟨diff, stored (data t ht), diff_shortest⟩
    rw [full, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  refine ⟨T, μ, trial, f, ?_⟩
  intro w hw
  have obs := two_observations f data (some diff) (fun _ hg => Decode.reply_answer
    (by decide) (stored hg) (ShortBits.shortest_answer_length matrix independent diff_shortest)) hw
  have eq := (f.1.read_eq hw).symm.trans obs
  have win : chooseWords matrix (by decide) (fun _ => keep) (dst input) (views w) = diff := by
    rw [chooseWords, obs]
    funext i
    fin_cases i <;> decide +kernel
  refine ⟨eq, win, ?_⟩
  have mem : some diff ∈ replies w := by rw [eq]; simp
  obtain ⟨e, he, hz⟩ := List.mem_map.mp mem
  obtain ⟨_, _, _, chain, _⟩ := (f.1.valid w hw).trace
  obtain ⟨_, _, _, _, _, _, _, words⟩ := chain.locate he hz
  exact ⟨e, he, (words.cells 0).1, (words.cells 1).1⟩

#print axioms host
#print axioms two_calls
#print axioms two_observations
#print axioms malformed_twice
#print axioms zeros_twice
#print axioms shortest_twice

end CVPRelease.SVPBoost.Boundary
