import ExactCVP.ReleaseReverseRAMImage

/-!
# Relocation and physical prices

The unpadded fragment at zero gives a data bound independent of the
enclosing code. We retain the original PC and opcode for the store proof.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated relocate_load consumed)

def LocalPrefix (P : Program) (base : ℕ) (s : State) (k cells d : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, v.halted = false ∧
    ∃ pc i, v.pc = base+pc ∧ pc < 383 ∧ P[v.pc]? = some (relocate base i) ∧
      seeds pc i = true ∧ legal pc i = true ∧ InstructionBounds cells d v.mem (relocate base i) ∧
      ∀ r p, i = .load r p → pc+1 < 383 ∧
        ∃ op, P[v.pc+1]? = some (relocate base op) ∧ consumed r op = true

variable {P : Program} {s v z : State} {base k cells d : ℕ} {W : Window} {u : Memory}

private theorem split_run (P : Program) (j : ℕ) (s : State) :
    run P (j+1) s = (step P s).bind (run P j) := rfl

private theorem live_fetch (live : s.halted = false)
    (path : run (image text) (k+1) s = PMF.pure z) (endLive : z.halted = false) :
    ∃ i, (image text)[s.pc]? = some i := by
  cases fetch : (image text)[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step (image text) s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [split_run, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at endLive
    contradiction

theorem image_length : (image text).length = 383 := by
  rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]

private theorem transfer (code : At P base ((image text).map (relocate base)))
    (a : Aligned base s v) (path : run (image text) k s = PMF.pure z) (endLive : z.halted = false)
    (bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds (image text) s k cells d) :
    LocalPrefix P base v k cells d := by
  induction k generalizing s v with
  | zero => intro j hj; omega
  | succ k ih =>
    obtain ⟨op, fetch⟩ := live_fetch a.left path endLive
    have check := checked_fetch image_checked fetch
    rw [Nat.zero_add] at check
    obtain ⟨⟨seed, valid⟩, next⟩ := check
    obtain ⟨atPc, limit⟩ := relocated code fetch
    have hit : P[v.pc]? = some (relocate base op) := a.pc.symm ▸ atPc
    have first : step (image text) s = PMF.pure (deterministicState s op) := by
      have eq : relocate 0 op = op := by cases op <;> simp [relocate]
      simpa only [eq] using legal_step (P := image text) (base := 0) valid a.left
        (by rw [eq]; exact fetch)
    have second := legal_step valid a.right hit
    rintro (_ | j) hj y hy
    · obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      refine ⟨a.right, s.pc, op, a.pc, limit.trans_eq image_length, hit, seed, valid, ?_, ?_⟩
      · rw [a.mem]
        exact GaussRAM.bounds_relocate base (bounds 0 (Nat.succ_pos _) s
          ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
      · intro r p eq
        obtain ⟨ins, read, use⟩ := next r p eq
        obtain ⟨read', lt⟩ := relocated code read
        rw [← Nat.add_assoc, ← a.pc] at read'
        exact ⟨lt.trans_eq image_length, _, read', use⟩
    · rw [split_run, first, PMF.pure_bind] at path
      rw [split_run, second, PMF.pure_bind] at hy
      apply ih (a.advance op) path _ j (Nat.lt_of_succ_lt_succ hj) y hy
      intro l hl x hx
      apply bounds (l+1) (Nat.succ_lt_succ hl) x
      rwa [split_run, first, PMF.pure_bind]

theorem local_prefix (path : Steps W text s.mem u k)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    LocalPrefix P s.pc s k W.hi (W.env 383).width := by
  obtain ⟨y, _, _, running, exec⟩ := path (init s.mem) rfl
  have ref := exec (image text) rfl (At.self _) 383 (by rw [text_size]; exact le_rfl)
  rw [image_at] at code
  exact transfer code (s := init s.mem) (v := s) ⟨rfl, rfl, rfl, live⟩
    ref.run (running rfl) ref.prefix

theorem LocalPrefix.bounds (h : LocalPrefix P base s k cells d) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k cells d := by
  intro j hj v hv _ i fetch
  obtain ⟨_, _, _, _, _, eq, _, _, bound, _⟩ := h j hj v hv
  obtain rfl := Option.some.inj (fetch.symm.trans eq)
  exact bound

/-- One deterministic trace through the host, including all transfers
and every actual instruction cost. -/
theorem LocalPrefix.trace (h : LocalPrefix P base s k cells d)
    (path : run P k s = PMF.pure z) : ∃ q ops, PriceTrace P s z k q ops := by
  induction k generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state path
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨live, _, op, _, _, fetch, _, ok, _⟩ :=
      h 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s (relocate base op)
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      rw [split_run, legal_step ok live fetch, PMF.pure_bind]
    have tail : LocalPrefix P base u k cells d := by
      intro j hj y hy
      exact h (j+1) (by omega) y (by rwa [split])
    rw [split] at path
    obtain ⟨v, ops, tr⟩ := ih tail path
    refine ⟨fun j => Nat.casesOn j s v, fun j => Nat.casesOn j (relocate base op) ops, rfl,
      tr.finish, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [split]
        exact tr.path j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      · exact tr.fetch j (by omega)
    · rintro (_ | j) hj
      · exact tr.start
      · exact tr.next j (by omega)

#print axioms local_prefix
#print axioms LocalPrefix.trace

end CVPRelease.ReverseRAM
