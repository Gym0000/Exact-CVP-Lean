import ExactCVP.ReleaseNetFrontPlaced

/-! # Relocation and the actual instruction prices

A reference copy at address zero gives operand bounds independent of the
caller's PC. The physical trace still uses the relocated jumps and costs.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (Aligned relocate PriceTrace)

variable {w : Window} {p n H : ℕ} {x : Tape n H}
  {P : RAMProgram} {s z y : RAMState}
variable {base cells d k : ℕ} {ref last : RAMState} {i : RAMInstr}

def allowed : RAMInstr → Bool
  | .const .. | .add .. | .sub .. | .mul .. | .ediv .. | .load .. | .jmpPos .. => true
  | _ => false

noncomputable def image : RAMProgram := ramFragment ctl (lowered frontText) 0

theorem image_allowed : image.all allowed = true := by
  change (ramFragment ctl (.seq (lowered header) (lowered guardText)) 0).all allowed = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq, List.all_append, Bool.and_eq_true]
  exact ⟨rfl, rfl⟩

theorem image_at (base : ℕ) :
    ramFragment ctl (lowered frontText) base = image.map (relocate base) :=
  GaussRAM.fragment_shift base _ 0

private theorem deterministic (live : s.halted = false) (fetch : P[s.pc]? = some i)
    (ok : allowed i = true) :
    ramStep P s = PMF.pure (nextState s i) := by
  apply LinftySVP.Algorithm.step_deterministic P s i live fetch
  · intro h
    rw [h] at ok
    cases ok
  · intro r h
    rw [h] at ok
    cases ok

private theorem more (P : RAMProgram) (k : ℕ) (s : RAMState) :
    ramRun P (k+1) s = (ramStep P s).bind (ramRun P k) := rfl

private theorem fetch_ref (live : ref.halted = false)
    (path : ramRun image (k+1) ref = PMF.pure last) (running : last.halted = false) :
    ∃ op, image[ref.pc]? = some op ∧ allowed op = true := by
  cases fetch : image[ref.pc]? with
  | some op => exact ⟨op, rfl, List.all_eq_true.mp image_allowed op (List.mem_of_getElem? fetch)⟩
  | none =>
    have stop : ramStep image ref = PMF.pure {ref with halted := true} := by
      simp [ramStep, FasterSVP.RAM.step, live, fetch]
    rw [more, stop, PMF.pure_bind, LinftySVP.Algorithm.run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at running
    contradiction

/-- The entire placed execution with the exact fetched instructions,
including a data-width certificate for every reached state before the exit. -/
structure Trace (P : RAMProgram) (s z : RAMState) (k cells d : ℕ)
    (q : ℕ → RAMState) (ops : ℕ → RAMInstr) : Prop extends PriceTrace P s z k q ops where
  paid : ∀ j < k, (q j).halted = false ∧ allowed (ops j) = true ∧
    InstructionBounds cells d (q j).mem (ops j)

private theorem aligned_trace (code : At P base (image.map (relocate base)))
    (a : Aligned base ref s) (path : ramRun image k ref = PMF.pure last)
    (running : last.halted = false) (bound : LinkedBounds.PrefixBounds image ref k cells d)
    (ret : ramRun P k s = PMF.pure z) : ∃ q ops, Trace P s z k cells d q ops := by
  induction k generalizing ref s with
  | zero =>
    have eq : s = z := ExpLoop.same_state ret
    exact ⟨fun _ => s, fun _ => .halt, ⟨rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj),
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    obtain ⟨op, fetch, ok⟩ := fetch_ref a.left path running
    have placed : P[s.pc]? = some (relocate base op) := by
      have hr : ref.pc < image.length := (List.getElem?_eq_some_iff.mp fetch).choose
      rw [a.pc, code ref.pc (by simpa using hr), List.getElem?_map, fetch]
      rfl
    have legal : allowed (relocate base op) = true := by cases op <;> exact ok
    have left := deterministic a.left fetch ok
    have right := deterministic a.right placed legal
    have safe : InstructionBounds cells d s.mem (relocate base op) := by
      rw [a.mem]
      exact GaussRAM.bounds_relocate base (bound 0 (by omega) ref
        ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
    have tail : LinkedBounds.PrefixBounds image (nextState ref op) k cells d := by
      intro j hj t ht
      apply bound (j+1) (by omega) t
      rwa [more, left, PMF.pure_bind]
    rw [more, left, PMF.pure_bind] at path
    rw [more, right, PMF.pure_bind] at ret
    obtain ⟨q, ops, tr⟩ := ih (a.advance op) path tail ret
    refine ⟨fun j => Nat.casesOn j s q, fun j => Nat.casesOn j (relocate base op) ops,
      ⟨rfl, tr.finish, ?_, ?_, ?_⟩, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [more, right, PMF.pure_bind]
        exact tr.path j (by omega)
    · rintro (_ | j) hj
      · exact placed
      · exact tr.fetch j (by omega)
    · rintro (_ | j) hj
      · exact tr.start
      · exact tr.next j (by omega)
    · rintro (_ | j) hj
      · exact ⟨a.right, legal, safe⟩
      · exact tr.paid j (by omega)

def dataWidth (w : Window) := w.width + addrBits w.hi + 2

theorem Execution.trace (g : Execution w P s z p x) :
    ∃ q ops, Trace P s z (ticks x) w.hi (dataWidth w) q ops := by
  let init : RAMState := ⟨0, s.mem, false, 0, 0⟩
  obtain ⟨last, _, _, running, span⟩ := g.path.steps init rfl
  have ref := span image rfl (At.self image) w.hi (by
    change 0 + 136 ≤ w.hi
    have := g.bounds.room
    omega)
  have bound := ref.prefix
  rw [Window.env, max_self] at bound
  have code := g.atPC
  rw [image_at] at code
  exact aligned_trace (ref := init) code ⟨rfl, rfl, rfl, g.start⟩ ref.run
    (running rfl) bound g.toPlaced.returned

theorem Execution.operands (g : Execution w P s z p x) :
    LinkedBounds.PrefixBounds P s (ticks x) w.hi (dataWidth w) := by
  obtain ⟨q, ops, tr⟩ := g.trace
  intro j hj t ht _ op fetch
  rw [tr.path j hj.le] at ht
  obtain rfl : t = q j := (PMF.mem_support_pure_iff _ _).mp ht
  obtain rfl := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  exact (tr.paid j hj).2.2

theorem Execution.charge (g : Execution w P s z p x) :
    (∃ q ops, Trace P s z (ticks x) w.hi (dataWidth w) q ops ∧
      z.time = s.time + ∑ j ∈ Finset.range (ticks x), ramCost (q j).mem (ops j)) ∧
    z.time ≤ s.time + w.unit (s.pc+136) * ticks x ∧
    z.time ≤ s.time + w.unit (s.pc+136) * budget H := by
  obtain ⟨q, ops, tr⟩ := g.trace
  exact ⟨⟨q, ops, tr, tr.toPriceTrace.time⟩, (g.span (s.pc+136) le_rfl).time,
    (g.toPlaced.charged (L := s.pc+136) le_rfl).2⟩

#print axioms image
#print axioms image_allowed
#print axioms Execution.trace
#print axioms Execution.operands
#print axioms Execution.charge
end CVPRelease.NetFront
