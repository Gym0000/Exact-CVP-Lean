import ExactCVP.ReleaseWeighAllFull

/-!
# Charging one and the same deterministic execution

A live return of the fragment placed alone at zero forces every fetch before
return to lie in that fragment. Relocation then supplies the caller's actual
instruction sequence, including the indirect operations and absolute jumps.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

open GaussRAM (Aligned PriceTrace relocate)

private def ordinary : Instr → Bool
  | .randBit _ | .halt => false
  | _ => true

private theorem clean_locations (t : Stmt) (pc : ℕ) :
    (locations ctl t pc).all (fun e => ordinary e.instruction) = coinFree t := by
  induction t generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb => simp [locations, coinFree, ha, hb]
  | ifPos r a b ha hb =>
    simp only [locations, List.all_append, List.all_cons, List.all_nil, ha, hb, coinFree]
    simp [ordinary, Event.instruction, Op.instruction, Bool.and_comm]
  | whilePos r b hb =>
    simp only [locations, List.all_append, List.all_cons, List.all_nil, hb, coinFree]
    simp [ordinary, Event.instruction, Op.instruction]

variable {P image : Program} {s z u y : State} {n base : ℕ}

private theorem ordinary_step {i : Instr} (ok : ordinary i = true)
    (live : s.halted = false) (fetch : P[s.pc]? = some i) :
    step P s = PMF.pure (deterministicState s i) := by
  apply step_deterministic P s i live fetch
  · rintro rfl
    cases ok
  · rintro a rfl
    cases ok

private theorem more (P : Program) (j : ℕ) (s : State) :
    run P (j+1) s = (step P s).bind (run P j) := rfl

private theorem fetch_image (clean : image.all ordinary = true)
    (live : u.halted = false) (path : run image (n+1) u = PMF.pure y)
    (running : y.halted = false) :
    ∃ i, image[u.pc]? = some i ∧ ordinary i = true := by
  cases fetch : image[u.pc]? with
  | some i =>
    exact ⟨i, rfl, List.all_eq_true.mp clean i (List.mem_of_getElem? fetch)⟩
  | none =>
    have stop : step image u = PMF.pure {u with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [more, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at running
    contradiction

private theorem trace_aux (clean : image.all ordinary = true)
    (code : At P base (image.map (relocate base)))
    (aligned : Aligned base u s) (ref : run image n u = PMF.pure y)
    (running : y.halted = false) (path : run P n s = PMF.pure z) :
    ∃ q op, PriceTrace P s z n q op := by
  induction n generalizing s u with
  | zero =>
    have eq : s = z := ExpLoop.same_state path
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨i, get, ok⟩ := fetch_image clean aligned.left ref running
    have placed : P[s.pc]? = some (relocate base i) := by
      have pos : u.pc < image.length := List.getElem?_eq_some_iff.mp get |>.choose
      rw [aligned.pc, code u.pc (by simpa using pos), List.getElem?_map, get]
      rfl
    have ok' : ordinary (relocate base i) = true := by cases i <;> exact ok
    have first := ordinary_step ok' aligned.right placed
    have split (j : ℕ) : run P (j+1) s = run P j (deterministicState s (relocate base i)) := by
      rw [more, first, PMF.pure_bind]
    rw [more, ordinary_step ok aligned.left get, PMF.pure_bind] at ref
    rw [split] at path
    obtain ⟨q, ops, t⟩ := ih (aligned.advance i) ref path
    refine ⟨fun j => Nat.casesOn j s q, fun j => Nat.casesOn j (relocate base i) ops,
      rfl, t.finish, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [split]
        exact t.path j (by omega)
    · rintro (_ | j) hj
      · exact placed
      · exact t.fetch j (by omega)
    · rintro (_ | j) hj
      · exact t.start
      · exact t.next j (by omega)

/-- The price trace is in the caller, including the actual placement-dependent targets. -/
theorem trace_of_steps {W : Window} {t : Text} {m : Memory}
    (clean : coinFree (lowered t) = true) (cert : Steps W t s.mem m n)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered t) s.pc))
    (path : run P n s = PMF.pure z) :
    ∃ q op, PriceTrace P s z n q op := by
  let img := fragment ctl (lowered t) 0
  have ok : img.all ordinary = true := by
    unfold img fragment
    rw [List.all_map]
    exact (clean_locations _ _).trans clean
  obtain ⟨y, _, _, running, all⟩ := cert (init s.mem) rfl
  have ref := all img rfl (At.self img) _ le_rfl
  have shift : fragment ctl (lowered t) s.pc = img.map (relocate s.pc) :=
    GaussRAM.fragment_shift s.pc _ 0
  rw [shift] at code
  exact trace_aux ok code (u := init s.mem) ⟨rfl, rfl, rfl, live⟩ ref.run (running rfl) path

/-- A sparse peak bound for arbitrary entry states, including states where
the recorded peak is smaller than the space of the supplied memory. -/
theorem trace_peak {q : ℕ → State} {op : ℕ → Instr} (tr : PriceTrace P s z n q op) :
    z.peak ≤ max s.peak (space s.mem + 2 * (z.time - s.time)) := by
  have grow (i : ℕ) (hi : i ≤ n) :
      s.time ≤ (q i).time ∧
      space (q i).mem ≤ space s.mem + 2 * ((q i).time - s.time) ∧
      (q i).peak ≤ max s.peak (space s.mem + 2 * ((q i).time - s.time)) := by
    induction i with
    | zero => simp [tr.start]
    | succ i ih =>
      obtain ⟨before, old, peak⟩ := ih (by omega)
      have spaceStep := exec_space_growth (op i) (q i).mem (q i).pc
      rw [tr.next i hi]
      change s.time ≤ (q i).time + instructionCost (q i).mem (op i) ∧
        space ((op i).exec (q i).pc (q i).mem).2 ≤ _ ∧
        max (q i).peak (space ((op i).exec (q i).pc (q i).mem).2) ≤ _
      simp only [deterministicState, FasterSVP.RAM.State.advance]
      omega
  rw [← tr.finish]
  exact (grow n le_rfl).2.2

#print axioms trace_of_steps
#print axioms trace_peak

end CVPRelease.WeighAll
