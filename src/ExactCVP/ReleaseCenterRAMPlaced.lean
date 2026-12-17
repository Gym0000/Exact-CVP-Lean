import ExactCVP.ReleaseCenterRAMRuns
import ExactCVP.ReleaseCenterRAMSpace

/-! # Charged return in a caller, with a placement-independent data bound -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

variable {s z : State} {P : Program} {L k : ℕ} {c : ℚ}

/-- Explicit charge for the caller's code limit L. -/
def charge (W : Window) (L n H Y : ℕ) :=
  let A := ScalarBounds.bits (max W.hi L)
  (1 + 3*A + Nat.pow (W.width + A + 3) 2) * ticks n H Y

theorem charge_eq (W : Window) (L n H Y : ℕ) :
    charge W L n H Y = W.unit L * ticks n H Y := by
  unfold charge
  rw [ScalarBounds.bits_eq_size]
  rfl

/-- No auxiliary array is reserved by the center. The vector is omitted
from the address bound when its span is empty. -/
def window (row vec n H Y : ℕ) : Window :=
  ⟨258, max (row + 2 + 2*n) (if n = 0 then 0 else vec + n), width n H Y, Nat.le_refl _⟩

theorem tight (ha : Spine.Fits H a) (hf : ∀ j, Spine.Fits H (f j))
    (hx : ∀ j, (x j).natAbs.size ≤ Y) (hr : 256 < row) (hv : 0 < n → 256 < vec) :
    Bounds (window row vec n H Y) row vec a f x H Y := by
  refine ⟨ha, hf, hx, hr, le_max_left .., fun h => ⟨hv h, ?_⟩, le_rfl⟩
  simp only [window, h.ne']
  exact le_max_right ..

/-- All fields refer to the same return state and the same instruction count. -/
structure Execution (W : Window) (L : ℕ) (P : Program) (s z : State)
    (n H Y : ℕ) (c : ℚ) (k : ℕ) : Prop where
  result : Output c (width n H Y) z.mem
  count : k ≤ ticks n H Y
  pc : z.pc = s.pc + 76
  live : z.halted = false
  span : Span W L P s z k
  pre : PrefixIn text s.mem k writes
  stores : WritePrefix P s k writes
  frame : SameOutside writes s.mem z.mem
  data : LocalPrefix P s.pc 76 s k W.hi (W.env 0).width
  cost : ∃ states ops, PriceTrace P s z k states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range k, instructionCost (states j).mem (ops j)
  time : z.time ≤ s.time + charge W L n H Y
  peak : z.peak ≤ max s.peak (space s.mem + 17*((W.env 0).width+11))
  spaceOut : space z.mem ≤ space s.mem + 17*((W.env 0).width+11)

theorem Execution.continue_run (e : Execution W L P s z n H Y c k) (extra : ℕ) :
    run P (k + extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.preserved (e : Execution W L P s z n H Y c k)
    (j : ℕ) (hj : j ≤ k) (v : State) (hv : v ∈ (run P j s).support) :
    SameOutside writes s.mem v.mem ∧ v.mem 220 = s.mem 220 ∧ v.mem 221 = s.mem 221 ∧
      v.mem 224 = s.mem 224 ∧ v.mem 225 = s.mem 225 ∧
      ∀ i, 240 ≤ i → i ≠ 256 → v.mem i = s.mem i := by
  have f := e.stores.frame j hj v hv
  exact ⟨f, protected_cells f 220 (by decide), protected_cells f 221 (by decide),
    protected_cells f 224 (by decide), protected_cells f 225 (by decide),
    fun i _ _ => protected_cells f i (by omega)⟩

/-- Every intermediate word is either the caller's original word or fits
the data limit with a single carry bit. In particular the input coordinate
budget occurs just once, even immediately after a multiplication. -/
theorem Execution.word (e : Execution W L P s z n H Y c k)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (j : ℕ) (hj : j ≤ k) (v : State) (hv : v ∈ (run P j s).support) (a : ℕ) :
    v.mem a = s.mem a ∨ bits (v.mem a) ≤ (W.env 0).width + 1 := by
  obtain ⟨states, ops, tr, _⟩ := e.cost
  rw [tr.path j hj] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  exact changed_bits tr code e.data e.pc j hj a

theorem place_output (room : 256 < W.hi)
    (proof : Runs W text s.mem (ticks n H Y) writes (Output c (width n H Y)))
    (live : s.halted = false) :
    ∃ z k, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) → ∀ L, s.pc + 76 ≤ L →
      Execution W L P s z n H Y c k := by
  obtain ⟨u, steps, path, budget, out, frame, pre⟩ := proof
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  rw [text_size] at pc
  subst u
  refine ⟨z, steps, fun P code L limit => ?_⟩
  have span := actual P live code L (by rw [text_size]; exact limit)
  have data := local_prefix text_checked path live code
  have env : W.env 76 = W.env 0 := by
    simp only [Window.env, max_eq_left (show 76 ≤ W.hi by omega), Nat.max_zero]
  rw [text_size, env] at data
  obtain ⟨q, ops, tr⟩ := data.trace span.run
  have size := prefix_space tr code data pc steps le_rfl
  rw [tr.finish] at size
  refine ⟨out, budget, pc, running live, span, pre, data.stores, frame, data,
    ⟨q, ops, tr, tr.time⟩, ?_, peak_bound tr code data pc, size⟩
  rw [charge_eq]
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _)

/-- State and fuel are fixed before choosing the enclosing program. -/
theorem placed (b : Bounds W row vec a f x H Y) (h : Resident s.mem row vec a f x)
    (live : s.halted = false) :
    ∃ z k, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) → ∀ L, s.pc + 76 ≤ L →
      Execution W L P s z n H Y (a - ∑ j, (x j : ℚ) * f j) k :=
  place_output b.room (runs b h) live

theorem execution (b : Bounds W row vec a f x H Y) (h : Resident s.mem row vec a f x)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z k, Execution W P.length P s z n H Y (a - ∑ j, (x j : ℚ) * f j) k := by
  obtain ⟨z, k, place⟩ := placed b h live
  exact ⟨z, k, place P code P.length (placement_limit code (by rw [text_size]; decide))⟩

#print axioms charge
#print axioms window
#print axioms placed
#print axioms execution
#print axioms Execution.preserved

end CVPRelease.CenterRAM

