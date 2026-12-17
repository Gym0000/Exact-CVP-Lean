import ExactCVP.ReleasePickTicketPlaced

/-!
# Operand widths independent of the code location

The caller pays for absolute jump addresses in the clock. We bound the data
separately by comparing the execution with a placement at zero.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned relocate PriceTrace)

def dataWidth (w : Window) := w.width + addressBits w.hi + 2

/-- The only indirect instruction in this image is a load. -/
def allowed : Instr → Bool
  | .const .. | .add .. | .sub .. | .ediv .. | .load .. | .jmpPos .. => true
  | _ => false

noncomputable def image : Program := fragment ctl (lowered pickText) 0

theorem image_allowed : image.all allowed = true := rfl

variable {P : Program} {s z u v : State} {base cells d k : ℕ} {i : Instr}

private theorem step_eq (live : s.halted = false) (fetch : P[s.pc]? = some i)
    (ok : allowed i = true) : step P s = PMF.pure (deterministicState s i) := by
  apply step_deterministic P s i live fetch
  · intro h
    rw [h] at ok
    cases ok
  · intro r h
    rw [h] at ok
    cases ok

private theorem run_succ (P : Program) (k : ℕ) (s : State) :
    run P (k+1) s = (step P s).bind (run P k) := rfl

private theorem fetch_at_zero (live : u.halted = false)
    (path : run image (k+1) u = PMF.pure z) (running : z.halted = false) :
    ∃ i, image[u.pc]? = some i ∧ allowed i = true := by
  cases fetch : image[u.pc]? with
  | some i =>
    exact ⟨i, rfl, List.all_eq_true.mp image_allowed i (List.mem_of_getElem? fetch)⟩
  | none =>
    have stop : step image u = PMF.pure {u with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [run_succ, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at running
    contradiction

/-- Bounds for instructions fetched from the caller even at a very large PC. -/
def Priced (P : Program) (s : State) (k cells d : ℕ) : Prop :=
  ∀ j < k, ∀ q ∈ (run P j s).support, q.halted = false ∧
    ∃ i, P[q.pc]? = some i ∧ allowed i = true ∧ InstructionBounds cells d q.mem i

private theorem transfer_priced (code : At P base (image.map (relocate base)))
    (a : Aligned base u v) (path : run image k u = PMF.pure z) (running : z.halted = false)
    (bound : LinkedBounds.PrefixBounds image u k cells d) : Priced P v k cells d := by
  induction k generalizing u v with
  | zero => intro j hj; omega
  | succ k ih =>
    obtain ⟨op, fetch, ok⟩ := fetch_at_zero a.left path running
    have placed : P[v.pc]? = some (relocate base op) := by
      have inRange : u.pc < image.length := (List.getElem?_eq_some_iff.mp fetch).choose
      rw [a.pc, code u.pc (by simpa using inRange), List.getElem?_map, fetch]
      rfl
    have legal : allowed (relocate base op) = true := by cases op <;> exact ok
    have left := step_eq a.left fetch ok
    have right := step_eq a.right placed legal
    rintro (_ | j) hj q hq
    · obtain rfl : q = v := (PMF.mem_support_pure_iff _ _).mp hq
      refine ⟨a.right, _, placed, legal, ?_⟩
      rw [a.mem]
      exact GaussRAM.bounds_relocate base (bound 0 (by omega) u
        ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
    · rw [run_succ, left, PMF.pure_bind] at path
      rw [run_succ, right, PMF.pure_bind] at hq
      apply ih (a.advance op) path _ j (by omega) q hq
      intro l hl t ht
      apply bound (l+1) (by omega) t
      rwa [run_succ, left, PMF.pure_bind]

theorem Priced.bounds (h : Priced P s k cells d) : LinkedBounds.PrefixBounds P s k cells d := by
  intro j hj q hq _ op fetch
  obtain ⟨_, i, he, _, small⟩ := h j hj q hq
  obtain rfl := Option.some.inj (he.symm.trans fetch)
  exact small

/-- Construct one trace whose successive states also witness the exact price sum. -/
theorem Priced.trace (h : Priced P s k cells d) (ret : run P k s = PMF.pure z) :
    ∃ q ops, PriceTrace P s z k q ops := by
  induction k generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state ret
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj),
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    obtain ⟨live, op, fetch, ok, _⟩ := h 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let v := deterministicState s op
    have tail (j : ℕ) : run P (j+1) s = run P j v := by
      rw [run_succ, step_eq live fetch ok, PMF.pure_bind]
    have next : Priced P v k cells d :=
      fun j hj a ha => h (j+1) (by omega) a (by rwa [tail])
    rw [tail] at ret
    obtain ⟨states, ops, g⟩ := ih next ret
    refine ⟨fun j => Nat.casesOn j s states, fun j => Nat.casesOn j op ops,
      rfl, g.finish, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [tail]
        exact g.path j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      · exact g.fetch j (by omega)
    · rintro (_ | j) hj
      · exact g.start
      · exact g.next j (by omega)

variable {w : Window} {n src r : ℕ} {A : Fin n → ℕ} {i₀ : Fin n}
  {x : Weights.FlatTape (Weights.Pure.total A) r}

theorem Execution.priced (f : Execution w P s z base src A i₀ x) :
    Priced P s (ticks A x) w.hi (dataWidth w) := by
  let start : State := ⟨0, s.mem, false, 0, 0⟩
  obtain ⟨q, _, _, running, span⟩ := f.path.steps start rfl
  have ref := span image rfl (At.self image) w.hi (by
    change 0 + 74 ≤ w.hi
    have := f.bounds.room
    omega)
  have bound := ref.prefix
  rw [Window.env, max_self] at bound
  have code : At P s.pc (image.map (relocate s.pc)) := by
    unfold image
    rw [← GaussRAM.fragment_shift, Nat.add_zero]
    exact f.atPC
  exact transfer_priced (u := start) code ⟨rfl, rfl, rfl, f.start⟩ ref.run (running rfl) bound

#print axioms image_allowed
#print axioms Priced.trace
#print axioms Execution.priced

end CVPRelease.PickTicket
