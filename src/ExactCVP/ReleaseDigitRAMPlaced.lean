import ExactCVP.ReleaseDigitRAMLoop

/-!
# Arbitrary placement and explicit log-cost RAM bounds

The caller can choose any suitable window and code limit. The concrete
specialization derives all bounds from the three input words and entry PC.
None of the window parameters is an input register.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (State Program run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (digits)
open Chunks (Follows indirect)

variable {W : Window} {out n a L : ℕ} {P : Program} {s z : State}

/-- Every field describes the same physical run of the caller. -/
structure Execution (W : Window) (L out n a : ℕ) (P : Program) (s z : State) : Prop where
  result : Output out n a z.mem
  next : z.pc = s.pc + 24
  live : z.halted = false
  steps : Steps W text s.mem z.mem (ticks n)
  span : Span W L P s z (ticks n)
  pre : PrefixIn text s.mem (ticks n) (writes out n)
  stores : WritePrefix P s (ticks n) (writes out n)
  frame : SameOutside (writes out n) s.mem z.mem
  accesses : Follows P s (accessLog out n a)

/-- The final state is chosen before specifying the surrounding code.
Only the located fragment is required to be present. -/
theorem placed (lay : Layout W out n a) (args : Args out n a s.mem)
    (live : s.halted = false) :
    ∃ z, ∀ P, At P s.pc (program s.pc) → ∀ L, s.pc + 24 ≤ L → Execution W L out n a P s z := by
  obtain ⟨u, path, done⟩ := exact_run lay args
  obtain ⟨z, mem, pc, running, act⟩ := path.steps s rfl
  subst u
  exact ⟨z, fun P code L lim =>
    ⟨done, pc, running live, path.steps, act P live code L lim, path.writes,
      path.writes P s rfl live code, path.frame, path.accesses P s rfl live code⟩⟩

theorem Execution.asRun (e : Execution W L out n a P s z) :
    Runs W text s.mem (ticks n) (writes out n) (fun u => u = z.mem ∧ Output out n a u) :=
  ⟨z.mem, ticks n, e.steps, le_rfl, ⟨rfl, e.result⟩, e.frame, e.pre⟩

theorem Execution.deterministic (e : Execution W L out n a P s z) :
    run P (15*n + 10) s = PMF.pure z := by
  rw [← ticks_eq]
  exact e.span.run

theorem Execution.continue_run (e : Execution W L out n a P s z) (extra : ℕ) :
    run P (ticks n + extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.preserved (e : Execution W L out n a P s z) (j : ℕ) (hj : j ≤ ticks n)
    (v : State) (hv : v ∈ (run P j s).support) : SameOutside (writes out n) s.mem v.mem :=
  e.stores.frame j hj v hv

/-- Zero-based store time for the coordinate visited in increasing order. -/
def storeTick (i : ℕ) := 7 + (i*(12+3)+1+6)

theorem storeTick_eq (i : ℕ) : storeTick i = 15*i+14 := by unfold storeTick; omega

theorem storeTick_lt (i : Fin n) : storeTick i.val < ticks n := by
  rw [ticks_eq, storeTick_eq]
  omega

theorem log_slot (out a : ℕ) (i : Fin n) :
    (accessLog out n a)[storeTick i.val]? = some (some (.write (out+i.val) (digits n a i))) := by
  let f := fun k : Fin n => bodyLog out a k.rev
  have len (k : Fin n) : (f k).length = 12 := rfl
  rw [accessLog, storeTick, List.getElem?_append_right (by simp)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left]
  rw [ScoreRAM.loop_tick len (a := 6) (by decide) n le_rfl i]
  have idx : (i.rev.castLE (le_refl n)).rev = i := Fin.rev_rev i
  unfold f
  rw [idx]
  rfl

/-- The observation is of the real opcode and its two source registers. -/
theorem Execution.store_at (e : Execution W L out n a P s z) (i : Fin n) :
    ∀ v ∈ (run P (storeTick i.val) s).support,
      indirect v.mem P[v.pc]? = some (.write (out+i.val) (digits n a i)) := by
  have lt : storeTick i.val < (accessLog out n a).length := by
    rw [log_length]
    exact storeTick_lt i
  intro v hv
  rw [e.accesses _ lt v hv]
  have obs := log_slot out a i
  rw [List.getElem?_eq_getElem lt] at obs
  exact Option.some.inj obs

/-- The only data addresses needed are the fixed bank and the output interval. -/
def high (out n : ℕ) := max 257 (out+n)

def machineWindow (out n a : ℕ) : Window := ⟨258, high out n, width n a, by decide⟩

def addressWidth (out n L : ℕ) := (max (high out n) L).size

def wordBound (out n a L : ℕ) :=
  max (MixedRadix.codeBits n) a.size + addressWidth out n L + 2

def tickPrice (out n a L : ℕ) :=
  1 + 3 * addressWidth out n L + (wordBound out n a L + 1)^2

theorem concrete_layout (sep : Separate out n) (a : ℕ) : Layout (machineWindow out n a) out n a :=
  ⟨le_max_left 257 _, le_max_right .., sep, by simp only [machineWindow, Window.env]; omega⟩

theorem window_width (out n a L : ℕ) :
    ((machineWindow out n a).env L).width = wordBound out n a L := rfl

theorem window_price (out n a L : ℕ) :
    (machineWindow out n a).unit L = tickPrice out n a L := rfl

theorem Execution.bounds (e : Execution (machineWindow out n a) L out n a P s z) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s (ticks n)
      (high out n) (wordBound out n a L) ∧
    z.time ≤ s.time + tickPrice out n a L * (15*n+10) := by
  rw [← ticks_eq]
  exact ⟨e.span.prefix, e.span.time⟩

/-- No supplied length limit, width, count, or radix parameter is needed.
The local code endpoint pays for all actual jump targets. -/
theorem execution (sep : Separate out n) (args : Args out n a s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z, Execution (machineWindow out n a) (s.pc+24) out n a P s z := by
  obtain ⟨z, h⟩ := placed (concrete_layout sep a) args live
  exact ⟨z, h P code _ le_rfl⟩

/-- Read n, a and the destination directly from a nonnegative descriptor. -/
theorem from_memory (hn : 0 ≤ s.mem 210) (ha : 0 ≤ s.mem 211) (ho : 0 ≤ s.mem 212)
    (sep : Separate (s.mem 212).toNat (s.mem 210).toNat)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let n := (s.mem 210).toNat
    let a := (s.mem 211).toNat
    let out := (s.mem 212).toNat
    ∃ z, Execution (machineWindow out n a) (s.pc+24) out n a P s z := by
  exact execution sep ⟨(Int.toNat_of_nonneg hn).symm, (Int.toNat_of_nonneg ha).symm,
    (Int.toNat_of_nonneg ho).symm⟩ live code

#print axioms placed
#print axioms Execution.store_at
#print axioms Execution.bounds
#print axioms execution
#print axioms from_memory

end CVPRelease.DigitRAM
