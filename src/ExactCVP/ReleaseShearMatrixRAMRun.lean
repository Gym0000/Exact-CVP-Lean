import ExactCVP.ReleaseShearMatrixRAMResult

/-! # Full physical run, exact clock and access schedule -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

/-- The same text is used for every dimension, level and placement. -/
def text : Text := .seq prepare (.seq clearText (.seq diagText liftText))
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 73 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 73 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, text_size]

def ticks (a : Request) := prepareTicks a +
  (scanTicks a.cells 3 + (scanTicks a.n 15 + scanTicks a.area 11))

/-- One test, one control write and one control jump per round, including each exit. -/
def rounds (a : Request) := (a.exponent+1) + ((a.cells+1) + ((a.n+1) + (a.area+1)))

def stores (a : Request) := a.cells + 2*a.n + 2*a.area

def schedule (a : Request) : Log :=
  prepareLog a ++ (scanLog (clearLog a) ++ (scanLog (diagLog a) ++ scanLog (liftLog a)))

def budget (n J : ℕ) := 22*n*n+19*n+5*J+31

theorem ticks_eq (a : Request) :
    ticks a = 7*a.cells + 19*a.n + 15*a.area + 5*a.exponent + 31 := by
  unfold ticks prepareTicks scanTicks
  ring

theorem ticks_le (a : Request) : ticks a ≤ budget a.n a.J := by
  rw [ticks_eq, budget, Nat.mul_assoc 22]
  have := a.area_le
  have := a.exp_le
  unfold Request.cells at *
  omega

theorem prepare_count (a : Request) {test : Option Access → Bool} (h : test none = false) :
    (prepareLog a).countP test = 0 := by
  simp only [prepareLog, List.countP_append, count_idle h, zero_add]
  rw [count_loop h (fun _ => count_idle h 2),Nat.mul_zero]

theorem store_count (a : Request) : (schedule a).countP isStore = stores a := by
  have h : isStore none = false := rfl
  have c : ∀ i, (clearLog a i).countP isStore = 1 := fun _ => rfl
  have d : ∀ i, (diagLog a i).countP isStore = 2 := fun _ => rfl
  have b : ∀ i, (liftLog a i).countP isStore = 2 := fun _ => rfl
  simp only [schedule, List.countP_append, prepare_count a h, count_scan h c, count_scan h d,
    count_scan h b, stores]
  omega

theorem load_count (a : Request) : (schedule a).countP isLoad = a.area := by
  have h : isLoad none = false := rfl
  have c : ∀ i, (clearLog a i).countP isLoad = 0 := fun _ => rfl
  have d : ∀ i, (diagLog a i).countP isLoad = 0 := fun _ => rfl
  have b : ∀ i, (liftLog a i).countP isLoad = 1 := fun _ => rfl
  simp only [schedule, List.countP_append, prepare_count a h, count_scan h c, count_scan h d,
    count_scan h b]
  omega

/-- Register 25 retains the dynamic dimension. -/
structure Result (a : Request) (s u : Memory) : Prop where
  output : Output a u
  ready : Ready a u
  frame : SameOutside (writes a) s u

theorem exact_run (l : Layout a W) (h : Input a s) :
    ∃ u, Trace W text s u (ticks a) (writes a) (schedule a) (rounds a) ∧ Result a s u := by
  obtain ⟨v,first,hv⟩ := prepare_run l h
  obtain ⟨y,second,hy,cleared⟩ := clear_run l hv
  obtain ⟨z,third,hz,diagonal⟩ := diag_run l hy
  obtain ⟨u,last,hu,binary⟩ := lift_run l hz
  have path := first.seq (second.seq (third.seq last))
  exact ⟨u,path,recover l cleared diagonal binary,hu,path.frame⟩

theorem runs (l : Layout a W) (h : Input a s) :
    Runs W text s (ticks a) (writes a) (Result a s) := by
  obtain ⟨_,path,out⟩ := exact_run l h
  exact path.toExactRun.runs out

/-- No bounds on the incoming memories beyond the seven descriptors and tags. -/
theorem release (l : Layout a W) (h : Input a s) :
    Runs W text s (budget a.n a.J) (writes a) (fun u =>
      Words a u ∧ u 25 = (a.n : ℤ) ∧ Input a u ∧
      ∀ p, 40 ≤ p → p ≠ 256 → p ∉ buffers a → u p = s p) := by
  apply (runs l h).mono Finset.Subset.rfl (ticks_le a)
  intro u fr out
  refine ⟨out.output.words, out.ready.dimN, out.ready.toInput, fun p lo ne outside => fr p ?_⟩
  rw [writes,Finset.mem_union,mem_scratch]
  exact not_or.mpr ⟨by omega,outside⟩

end CVPRelease.ShearMatrixRAM

