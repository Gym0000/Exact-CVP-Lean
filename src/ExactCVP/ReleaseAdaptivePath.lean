import ExactCVP.ReleaseRepeat
import ExactCVP.ReleaseSigned
import ExactCVP.ReleaseTranscript

/-!
# Local obligations for a returning adaptive computation

The program in a host is a single list of absolute machine instructions.
The representation can carry caller invariants, including the continuation PC.
Only a connector has a write prefix in the caller's finite set. The repeated
guest may transiently use its entire bank, which it restores on return.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Guest CVPRelease.Flow

/-- Observation ticks and charged machine time are separate quantities. -/
structure Charge where
  ticks : ℕ
  time : ℕ

def Charge.fits (d cap : Charge) : Prop := d.ticks ≤ cap.ticks ∧ d.time ≤ cap.time

structure Budget where
  enter : Charge
  guest : Charge
  leave : Charge
  leaf : Charge

def Budget.nodeTicks (b : Budget) := b.enter.ticks + b.guest.ticks + b.leave.ticks
def Budget.nodeTime (b : Budget) := b.enter.time + b.guest.time + b.leave.time
def Budget.ticks (b : Budget) (d : ℕ) := d * b.nodeTicks + b.leaf.ticks
def Budget.time (b : Budget) (d : ℕ) := d * b.nodeTime + b.leaf.time

variable {H Z : Program} {s t : State} {E : Finset ℕ} {cap d : Charge}

/-- A single deterministic connector. The charged interval ends live and
every write in the interval is checked, including overwritten scratch. -/
structure Move (H : Program) (E : Finset ℕ) (cap : Charge) (s t : State) (d : Charge) : Prop where
  path : Clear.Path H s t d.ticks d.time E
  bound : d.fits cap

theorem Move.frame (h : Move H E cap s t d) : SameOutside E s.mem t.mem := h.path.frame

theorem Move.well (h : Move H E cap s t d) (wf : WellFormed s) : WellFormed t :=
  Repeat.well_path h.path wf

/-- Eliminate a library certificate at the actual site. The limit for the
window price includes the absolute end PC. The charge recorded in the move
is the actual clock difference, even if the window estimate is loose. -/
theorem move_of_runs {w : Window} {body : Text} {post : Memory → Prop} {n L : ℕ}
    (cert : Runs w body s.mem n E post) (live : s.halted = false)
    (placed : Placed H s.pc (fragment ctl (lowered body) s.pc))
    (limit : s.pc + (lowered body).size ≤ L)
    (fuel : n ≤ cap.ticks) (price : w.unit L * n ≤ cap.time) :
    ∃ t d, Move H E cap s t d ∧ t.pc = s.pc + (lowered body).size ∧ post t.mem ∧
      SameOutside E s.mem t.mem ∧ PrefixIn body s.mem d.ticks E := by
  obtain ⟨m, j, steps, hj, value, frame, pre⟩ := cert
  obtain ⟨u, mem, pc, running, span⟩ := steps s rfl
  have ex := span H live placed L limit
  have memRun : u ∈ (run H j s).support := by rw [ex.run, PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H j s u memRun
  have bound := ex.time.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ hj).trans price) _)
  refine ⟨u, ⟨j, u.time - s.time⟩, ⟨⟨ex.run, running live, ?_, pre H s rfl live placed⟩,
    hj.trans fuel, ?_⟩, pc, mem.symm ▸ value, mem.symm ▸ frame, pre⟩
  · exact (Nat.add_sub_of_le mono).symm
  · exact Nat.sub_le_iff_le_add'.mpr bound

/-- A zero-length connector still uses the library's empty text at the
current absolute PC. No memory conditions or workspace are needed. -/
theorem stay (H : Program) (E : Finset ℕ) (cap : Charge) (live : s.halted = false) :
    Move H E cap s s ⟨0, 0⟩ := by
  let w : Window := ⟨258, 0, 0, by decide⟩
  have cert := Runs.skip w s.mem E (post := fun m => m = s.mem) rfl
  have pl : Placed H s.pc (fragment ctl (lowered .skip) s.pc) := by
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  obtain ⟨u, a, move, _, _, _, _⟩ :=
    move_of_runs (cap := ⟨0,0⟩) cert live pl le_rfl le_rfl (by rw [Nat.mul_zero])
  have zero : a.ticks = 0 := Nat.eq_zero_of_le_zero move.bound.1
  have eq : s = u := by
    have path := move.path.run_eq
    rw [zero] at path
    apply (PMF.mem_support_pure_iff ..).mp
    rw [← path]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  subst u
  exact ⟨⟨rfl, live, rfl, zero ▸ move.path.writes⟩, Nat.zero_le _, Nat.zero_le _⟩

/-- The memory reader specifies an actual output observable, even for a
tree with an abort value. The final invariant can also specify control flow. -/
structure Host (P : ℕ) (α : Type) where
  program : Program
  writes : Finset ℕ
  budget : Budget
  node : Walk.Tree P α → State → Prop
  result : α → State → Prop
  read : Memory → α

variable {P k : ℕ} {α : Type} {T : ℕ → ℕ} {M : Host P α}

def Host.frame (M : Host P α) := M.writes ∪ Repeat.scratch

structure Ready (M : Host P α) (tree : Walk.Tree P α) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  rep : M.node tree s

structure Done (M : Host P α) (a : α) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  rep : M.result a s
  read : M.read s.mem = a

/-- The allowance for one placed decision includes all repetitions and
the actual input length, placement, source pointer and bank boundary. -/
def callCharge (Z : Program) (T : ℕ → ℕ) (k F p pc : ℕ) (q : Walk.Query P) : Charge :=
  ⟨Repeat.steps (Signed.wire q).length (T P) (Vote.repetitions k),
   Repeat.time F p pc Z.length (Signed.wire q).length (T P) (Vote.repetitions k)⟩

/-- The caller supplies the standard repeated-call ABI at the reached PC. -/
structure Entry (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (q : Walk.Query P) (s u : State) (F p : ℕ) (d : Charge) : Prop where
  move : Move M.program M.writes M.budget.enter s u d
  placed : Placed M.program u.pc (Repeat.code u.pc Z)
  start : Repeat.Start F p (Vote.repetitions k) u (Signed.wire q)
  limit : (callCharge Z T k F p u.pc q).fits M.budget.guest

/-- These are exclusively deterministic obligations. For each reached site
the dispatcher must work for every physical End, with no promise of a
correct guest answer. Register 229 selects the represented successor. -/
structure Connectors (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ) : Prop where
  call : ∀ (q : Walk.Query P) (f : Bool → Walk.Tree P α) (s : State),
    Walk.Valid q → Ready M (.call q f) s →
    ∃ u F p d, Entry M Z T k q s u F p d ∧
      ∀ y : Exit Bool, Repeat.End Z F p (Vote.repetitions k) (T P) u (Signed.wire q) y →
        ∃ t e, Move M.program M.writes M.budget.leave y.state t e ∧
          M.node (f (Verdict.registerBit y)) t
  leaf : ∀ (a : α) (s : State), Ready M (.leaf a) s →
    ∃ t d, Move M.program M.writes M.budget.leaf s t d ∧ M.result a t ∧ M.read t.mem = a

#print axioms move_of_runs
#print axioms stay
#print axioms callCharge

end CVPRelease.Adaptive
