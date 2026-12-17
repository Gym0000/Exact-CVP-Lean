import ExactCVP.ReleaseCenterRAMImage

/-!
# Local instruction bounds under arbitrary relocation

The unpadded image at zero must fetch inside the image throughout a
returning execution. Transport the matching data operands to the caller.
Jump destinations can be larger and are charged at their placed prices.
-/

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

def LocalPrefix (P : Program) (base len : ℕ) (s : State) (k cells d : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, v.halted = false ∧
    base ≤ v.pc ∧ v.pc < base+len ∧
    ∃ i, P[v.pc]? = some i ∧ allowed i = true ∧ InstructionBounds cells d v.mem i ∧
      ∀ r p, i = .load r p → v.pc+1 < base+len ∧
        ∃ op, P[v.pc+1]? = some op ∧ uses r op = true

variable {P Q : Program} {s v z : State} {base len k cells d : ℕ}
  {W : Window} {t : Text} {m u : Memory}

private theorem split_run (Q : Program) (j : ℕ) (s : State) :
    run Q (j+1) s = (step Q s).bind (run Q j) := rfl

private theorem live_fetch (live : s.halted = false) (path : run Q (k+1) s = PMF.pure z)
    (endLive : z.halted = false) : ∃ i, Q[s.pc]? = some i := by
  cases fetch : Q[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step Q s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [split_run, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at endLive
    contradiction

private theorem transfer (ok : decoded Q = true) (code : At P base (Q.map (relocate base)))
    (a : Aligned base s v) (path : run Q k s = PMF.pure z) (endLive : z.halted = false)
    (bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds Q s k cells d) :
    LocalPrefix P base Q.length v k cells d := by
  induction k generalizing s v with
  | zero => intro j hj; omega
  | succ k ih =>
    obtain ⟨op, fetch⟩ := live_fetch a.left path endLive
    obtain ⟨valid, next⟩ := decoded_fetch ok fetch
    obtain ⟨atPc, limit⟩ := relocated code fetch
    have hit : P[v.pc]? = some (relocate base op) := a.pc.symm ▸ atPc
    have first := allowed_step valid a.left fetch
    have second := allowed_step (allowed_shift base valid) a.right hit
    rintro (_ | j) hj y hy
    · obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      have := a.pc
      refine ⟨a.right, by omega, by omega, _, hit, allowed_shift base valid, ?_, ?_⟩
      · rw [a.mem]
        exact GaussRAM.bounds_relocate base (bounds 0 (Nat.succ_pos _) s
          ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
      · intro r p eq
        obtain ⟨ins, read, use⟩ := next r p (relocate_load eq)
        obtain ⟨read', lt⟩ := relocated code read
        rw [← Nat.add_assoc, ← a.pc] at read'
        exact ⟨by omega, _, read', uses_shift base use⟩
    · rw [split_run, first, PMF.pure_bind] at path
      rw [split_run, second, PMF.pure_bind] at hy
      apply ih (a.advance op) path _ j (Nat.lt_of_succ_lt_succ hj) y hy
      intro l hl x hx
      apply bounds (l+1) (Nat.succ_lt_succ hl) x
      rwa [split_run, first, PMF.pure_bind]

theorem local_prefix (ok : decoded (image t) = true) (path : Steps W t s.mem u k)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    LocalPrefix P s.pc (lowered t).size s k W.hi (W.env (lowered t).size).width := by
  obtain ⟨y, _, _, running, exec⟩ := path (init s.mem) rfl
  have ref := exec (image t) rfl (At.self _) (lowered t).size (Nat.zero_add _).le
  rw [image_at] at code
  have h := transfer ok code (s := init s.mem) (v := s) ⟨rfl, rfl, rfl, live⟩
    ref.run (running rfl) ref.prefix
  rwa [show (image t).length = (lowered t).size from
    LinftySVP.Algorithm.Structured.fragment_length ..] at h

theorem LocalPrefix.bounds (h : LocalPrefix P base len s k cells d) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k cells d := by
  intro j hj v hv _ i fetch
  obtain ⟨_, _, _, op, eq, _, b, _⟩ := h j hj v hv
  obtain rfl := Option.some.inj (eq.symm.trans fetch)
  exact b

theorem LocalPrefix.stores (h : LocalPrefix P base len s k cells d) :
    WritePrefix P s k writes := by
  intro j hj v hv _ i fetch a hit
  obtain ⟨_, _, _, op, eq, valid, _⟩ := h j hj v hv
  obtain rfl := Option.some.inj (eq.symm.trans fetch)
  exact allowed_target valid hit

theorem checked_prefix (ok : decoded (image t) = true) (path : Steps W t m u k) :
    PrefixIn t m k writes := by
  rintro P s rfl live code
  exact (local_prefix ok path live code).stores

theorem LocalPrefix.trace (h : LocalPrefix P base len s k cells d)
    (path : run P k s = PMF.pure z) : ∃ q ops, PriceTrace P s z k q ops := by
  induction k generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state path
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨live, _, _, op, fetch, ok, _⟩ :=
      h 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s op
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      rw [split_run, allowed_step ok live fetch, PMF.pure_bind]
    have tail : LocalPrefix P base len u k cells d := by
      intro j hj y hy
      exact h (j+1) (by omega) y (by rwa [split])
    rw [split] at path
    obtain ⟨v, ops, tr⟩ := ih tail path
    refine ⟨fun j => Nat.casesOn j s v, fun j => Nat.casesOn j op ops, rfl, tr.finish,
      ?_, ?_, ?_⟩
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

#print axioms checked_prefix
#print axioms LocalPrefix.trace

end CVPRelease.CenterRAM

