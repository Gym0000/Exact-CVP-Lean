import ExactCVP.ReleaseResidueRAMRuns

/-! Relocation changes jump prices, while operand widths can be certified at PC zero. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned relocate PriceTrace)

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {k base cells d : ℕ} {op : LinftySVP.Algorithm.Instr}

/-- Only ordinary deterministic instructions appear, and the unique form of
store takes its pointer from 21 and its value from 24. -/
def allowed : LinftySVP.Algorithm.Instr → Bool
  | .add .. | .sub .. | .mul .. | .ediv .. | .emod .. | .const .. | .jmpPos .. => true
  | .load a b => Nat.beq a 24 && Nat.beq b 21
  | .store a b => Nat.beq a 21 && Nat.beq b 24
  | .randBit .. | .halt => false

def image : LinftySVP.Algorithm.Program := fragment ctl (lowered residueText) 0

theorem image_allowed : image.all allowed = true := rfl

private theorem single (live : s.halted = false) (fetch : P[s.pc]? = some op)
    (ok : allowed op = true) :
    LinftySVP.Algorithm.run P 1 s = PMF.pure (LinftySVP.Algorithm.deterministicState s op) := by
  rw [LinftySVP.Algorithm.run_one]
  apply LinftySVP.Algorithm.step_deterministic P s op live fetch
  · intro h
    rw [h] at ok
    cases ok
  · intro r h
    rw [h] at ok
    cases ok

/-- An actual instruction sequence with data bounds and live fetches. -/
structure Trace (P : LinftySVP.Algorithm.Program) (s z : LinftySVP.Algorithm.State)
    (k cells d : ℕ) (q : ℕ → LinftySVP.Algorithm.State) (ops : ℕ → LinftySVP.Algorithm.Instr) : Prop
    extends PriceTrace P s z k q ops where
  paid : ∀ j < k, (q j).halted = false ∧ allowed (ops j) = true ∧
    InstructionBounds cells d (q j).mem (ops j)

theorem Trace.bounds {q ops} (t : Trace P s z k cells d q ops) :
    LinkedBounds.PrefixBounds P s k cells d := by
  intro j hj y hy _ i fetch
  rw [t.path j hj.le] at hy
  obtain rfl : y = q j := (PMF.mem_support_pure_iff _ _).mp hy
  obtain rfl := Option.some.inj (fetch.symm.trans (t.fetch j hj))
  exact (t.paid j hj).2.2

private theorem relocate_trace {E : Finset ℕ} {xs : Ticket.Reads}
    (code : At P base (image.map (relocate base))) (a : Aligned base v s)
    (f : Ticket.Executed image E v k xs) (bound : LinkedBounds.PrefixBounds image v k cells d)
    (ret : LinftySVP.Algorithm.run P k s = PMF.pure z) :
    ∃ q ops, Trace P s z k cells d q ops := by
  induction f generalizing s with
  | done v =>
    have eq : s = z := ExpLoop.same_state ret
    exact ⟨fun _ => s, fun _ => .halt, ⟨rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @tick v u i k xs live fetch one _ _ ih =>
    have ok := List.all_eq_true.mp image_allowed i (List.mem_of_getElem? fetch)
    have placed : P[s.pc]? = some (relocate base i) := by
      have h : v.pc < image.length := (List.getElem?_eq_some_iff.mp fetch).choose
      rw [a.pc, code v.pc (by simpa using h), List.getElem?_map, fetch]
      rfl
    have legal : allowed (relocate base i) = true := by cases i <;> exact ok
    have eq := ExpLoop.same_state (one.symm.trans (single live fetch ok))
    subst u
    have next := single a.right placed legal
    have smaller : LinkedBounds.PrefixBounds image (LinftySVP.Algorithm.deterministicState v i)
        k cells d := by
      intro j hj t ht
      apply bound (1+j) (by omega) t
      rwa [LinftySVP.Algorithm.run_add, one, PMF.pure_bind]
    rw [Nat.add_comm k 1, LinftySVP.Algorithm.run_add, next, PMF.pure_bind] at ret
    obtain ⟨q, ops, tr⟩ := ih (a.advance i) smaller ret
    refine ⟨fun j => Nat.casesOn j s q, fun j => Nat.casesOn j (relocate base i) ops,
      ⟨rfl, tr.finish, ?_, ?_, ?_⟩, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [Nat.add_comm j 1, LinftySVP.Algorithm.run_add, next, PMF.pure_bind, Nat.add_comm 1 j]
        exact tr.path j (by omega)
    · rintro (_ | j) hj
      · exact placed
      · exact tr.fetch j (by omega)
    · rintro (_ | j) hj
      · exact tr.start
      · exact tr.next j (by omega)
    · rintro (_ | j) hj
      · refine ⟨a.right, legal, ?_⟩
        change InstructionBounds cells d s.mem (relocate base i)
        rw [a.mem]
        exact GaussRAM.bounds_relocate base (bound 0 hj v
          ((PMF.mem_support_pure_iff _ _).mpr rfl) live i fetch)
      · exact tr.paid j (by omega)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

def dataWidth (w : Window) := w.width + LinftySVP.Algorithm.addressBits w.hi + 2

/-- The same trace witnesses the price sum and the PC-independent data bound. -/
theorem Execution.priced (f : Execution w P s z p src dst x) :
    ∃ q ops, Trace P s z (ticks p x) w.hi (dataWidth w) q ops := by
  let start : LinftySVP.Algorithm.State := ⟨0, s.mem, false, 0, 0⟩
  obtain ⟨y, _, _, _, span⟩ := f.path.steps start rfl
  have ref := span image rfl (At.self image) w.hi (by
    change 0 + 59 ≤ w.hi
    have := f.bounds.room
    omega)
  have bound := ref.prefix
  rw [Window.env, max_self] at bound
  have code : At P s.pc (image.map (relocate s.pc)) := by
    unfold image
    rw [← GaussRAM.fragment_shift, Nat.add_zero]
    exact f.atPC
  exact relocate_trace code (v := start) ⟨rfl, rfl, rfl, f.start⟩
    (f.path.trace image start rfl rfl (At.self image)) bound f.toPlaced.returned

#print axioms allowed
#print axioms image
#print axioms Execution.priced

end CVPRelease.ResidueRAM
