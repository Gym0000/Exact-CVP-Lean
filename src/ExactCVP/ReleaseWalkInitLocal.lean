import ExactCVP.ReleaseWalkInitRun

/-!
# Local prices in an arbitrary caller

The tape library uses the length of the entire host as a bound on jump
targets. We prove agreement of every prefix with the same image placed
at the same address in isolation. This removes any dependence on the
length of an unrelated continuation. All execution statements about the
caller still concern its original state and program.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

open LinftySVP.Algorithm.LinkedBounds

variable {s u : State} {H : Program} {pc k j : ℕ}

/-- A comparison program for the locality proof. Its leading halts
make an escape below the entry PC observable. -/
def isolated (pc : ℕ) : Program := List.replicate pc .halt ++ code pc

theorem isolated_length (pc : ℕ) : (isolated pc).length = pc + 82 := by
  simp [isolated, code_length]

theorem isolated_at (pc : ℕ) : At (isolated pc) pc (code pc) := by
  intro d _
  simp [isolated, List.getElem?_append_right
    (show (List.replicate pc (.halt : Instr)).length ≤ pc+d by simp)]

def LiveTo (H : Program) (s : State) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ u ∈ (run H j s).support, u.halted = false

theorem inside (live : LiveTo (isolated s.pc) s k) (hj : j < k)
    (hu : u ∈ (run (isolated s.pc) j s).support) :
    s.pc ≤ u.pc ∧ u.pc < s.pc + 82 := by
  obtain ⟨v, hv⟩ := (step (isolated s.pc) u).support_nonempty
  have on := live _ hj.le u hu
  have on' : v.halted = false := by
    apply live (j+1) hj
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨u, hu, by rw [run_one]; exact hv⟩
  constructor
  · by_contra! early
    have stop : (isolated s.pc)[u.pc]? = some .halt := by
      simp [isolated, List.getElem?_append_left (l₂ := code s.pc)
        (by simpa using early : u.pc < (List.replicate s.pc (.halt : Instr)).length), early]
    rw [step_halt _ _ on stop] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    cases on'
  · by_contra! late
    have none : (isolated s.pc)[u.pc]? = none :=
      List.getElem?_eq_none (by rw [isolated_length]; exact late)
    simp only [FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, none] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    cases on'

theorem same_fetch (placed : At H s.pc (code s.pc))
    (live : LiveTo (isolated s.pc) s k) (hj : j < k)
    (hu : u ∈ (run (isolated s.pc) j s).support) :
    H[u.pc]? = (isolated s.pc)[u.pc]? := by
  obtain ⟨lo, hi⟩ := inside live hj hu
  have fit : u.pc - s.pc < (code s.pc).length := by rw [code_length]; omega
  have eq := (placed _ fit).trans (isolated_at _ _ fit).symm
  rwa [Nat.add_sub_of_le lo] at eq

/-- Equality includes the real clock and peak, and holds for all fuel
through the live return. No claim is made about later instructions. -/
theorem local_law (placed : At H s.pc (code s.pc))
    (live : LiveTo (isolated s.pc) s k) (hj : j ≤ k) :
    run H j s = run (isolated s.pc) j s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_add, run_add, ih (by omega)]
    apply Flow.bind_on
    intro v hv
    have same := same_fetch placed live hj hv
    simp only [run_one, FasterSVP.RAM.step, same]

variable {N h p tape F : ℕ} {w : Window}

/-- Clock allowance at this placement. It depends on the image end,
which bounds every relocated jump, and the actual window of operands. -/
def time (N h p F pc : ℕ) := (window N h p F).unit (pc+82) * ticks N h

def charge (N h p F pc : ℕ) : Adaptive.Charge :=
  ⟨ticks N h, time N h p F pc⟩

structure Resources (H : Program) (s : State) (N h tape p F : ℕ) : Prop where
  safe : TapeRAM.PrefixSafe H s (ticks N h) (time N h p F s.pc) (writes tape N h)
  bounds : PrefixBounds H s (ticks N h) F ((window N h p F).env (s.pc+82)).width
  pc : ∀ j < ticks N h, ∀ u ∈ (run H j s).support, s.pc ≤ u.pc ∧ u.pc < s.pc+82

theorem resources (pos : 0 < h) (high : 258 ≤ tape)
    (fits : tape + Walk.multiplierBits N h ≤ F) (a : Args s.mem N h tape p)
    (live : s.halted = false) (placed : At H s.pc (code s.pc)) :
    Resources H s N h tape p F := by
  obtain ⟨_, _, _, _, path⟩ := phases (room N h p (F := F) (by omega)) pos high fits a
    live (isolated_at s.pc)
  have safe := path.call.prefix_resources
  have bounds := path.call.bounds
  rw [isolated_length] at safe bounds
  have on : LiveTo (isolated s.pc) s (ticks N h) := fun j hj u hu => (safe j hj u hu).1
  constructor
  · intro j hj u hu
    rw [local_law placed on hj] at hu
    exact safe j hj u hu
  · intro j hj u hu ok op fetch
    rw [local_law placed on hj.le] at hu
    rw [same_fetch placed on hj hu] at fetch
    exact bounds j hj u hu ok op fetch
  · intro j hj u hu
    rw [local_law placed on hj.le] at hu
    exact inside on hj hu

#print axioms isolated
#print axioms local_law
#print axioms resources

end CVPRelease.WalkInit
