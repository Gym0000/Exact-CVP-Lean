import ExactCVP.ReleaseScalarLoopImage

/-!
# Trace under relocation

Placing the unpadded image at zero bounds the data operands independently
of the caller's PC. A live return excludes any earlier off-image fetch.
Relocation preserves the data while changing the prices of jumps.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open LinftySVP.WordRAM.Compiler
open GaussRAM (direct relocate PriceTrace Aligned)

/-- The only indirect instruction also has a certified successor
strictly before the end of this fragment. -/
def LocalOp (P : Program) (base : ℕ) (s : State) (i : Instr) : Prop :=
  direct i = true ∨ i = .load 24 21 ∧ s.pc+1 < base+272 ∧
    P[s.pc+1]? = some (.sub 24 24 23)

def LocalPrefix (P : Program) (base : ℕ) (s : State) (n cells d : ℕ) : Prop :=
  ∀ j < n, ∀ v ∈ (run P j s).support, v.halted = false ∧ base ≤ v.pc ∧ v.pc < base+272 ∧
    ∃ i, P[v.pc]? = some i ∧ LocalOp P base v i ∧ InstructionBounds cells d v.mem i

variable {P : Program} {s v z : State} {i : Instr} {base n cells d : ℕ}

private theorem live_fetch (live : s.halted = false) (path : run image (n+1) s = PMF.pure z)
    (endLive : z.halted = false) : ∃ i, image[s.pc]? = some i := by
  cases fetch : image[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step image s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    change (step image s).bind (run image n) = _ at path
    rw [stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at endLive
    contradiction

theorem LocalOp.step_eq (ok : LocalOp P base v i) (live : v.halted = false)
    (fetch : P[v.pc]? = some i) : step P v = PMF.pure (deterministicState v i) := by
  rcases ok with ok | ⟨rfl, _⟩
  · exact GaussRAM.direct_step ok live fetch
  · exact step_deterministic _ _ _ live fetch (by simp) (by simp)

private theorem relocate_fetch (code : At P base (image.map (relocate base))) {pc : ℕ}
    (h : image[pc]? = some i) :
    P[base+pc]? = some (relocate base i) ∧ pc < 272 := by
  have pos : pc < image.length := (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨?_, pos.trans_eq image_length⟩
  rw [code pc (by simpa only [List.length_map] using pos), List.getElem?_map, h]
  rfl

private theorem transfer_prefix (code : At P base (image.map (relocate base)))
    (a : Aligned base s v) (path : run image n s = PMF.pure z) (endLive : z.halted = false)
    (bounds : LinkedBounds.PrefixBounds image s n cells d) :
    LocalPrefix P base v n cells d := by
  induction n generalizing s v with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨op, fetch⟩ := live_fetch a.left path endLive
    obtain ⟨atPc, limit⟩ := relocate_fetch code fetch
    have hit : P[v.pc]? = some (relocate base op) := a.pc.symm ▸ atPc
    have both : LocalOp image 0 s op ∧ LocalOp P base v (relocate base op) := by
      rcases decoded_fetch image_decoded fetch with ok | ⟨rfl, next⟩
      · exact ⟨.inl ok, .inl (GaussRAM.direct_relocate _ ok)⟩
      · obtain ⟨inst, lt⟩ := relocate_fetch code next
        rw [← Nat.add_assoc, ← a.pc] at inst
        have := a.pc
        exact ⟨.inr ⟨rfl, by omega, next⟩, .inr ⟨rfl, by omega, inst⟩⟩
    have first := both.1.step_eq a.left fetch
    have second := both.2.step_eq a.right hit
    have split (A : Program) (x : State) (j : ℕ) :
        run A (j+1) x = (step A x).bind (run A j) := rfl
    rintro (_ | j) hj y hy
    · obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      have := a.pc
      refine ⟨a.right, by omega, by omega, _, hit, both.2, ?_⟩
      rw [a.mem]
      exact GaussRAM.bounds_relocate base (bounds 0 (Nat.succ_pos _) s
        ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left op fetch)
    · rw [split, first, PMF.pure_bind] at path
      rw [split, second, PMF.pure_bind] at hy
      apply ih (a.advance op) path _ j (Nat.lt_of_succ_lt_succ hj) y hy
      intro l hl x hx
      apply bounds (l+1) (Nat.succ_lt_succ hl) x
      rwa [split, first, PMF.pure_bind]

theorem local_prefix {W : Window} {u : Memory} (path : Steps W text s.mem u n)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    LocalPrefix P s.pc s n W.hi (W.env 272).width := by
  obtain ⟨y, _, _, running, exec⟩ := path (init s.mem) rfl
  have ref := exec image rfl (At.self image) 272 (by change 0 + 272 ≤ 272; decide)
  rw [image_at] at code
  exact transfer_prefix code (s := init s.mem) ⟨rfl, rfl, rfl, live⟩
    ref.run (running rfl) ref.prefix

theorem LocalPrefix.bounds (localRun : LocalPrefix P base s n cells d) :
    LinkedBounds.PrefixBounds P s n cells d := by
  intro j hj u hu _ op fetch
  obtain ⟨_, _, _, ins, eq, _, small⟩ := localRun j hj u hu
  obtain rfl := Option.some.inj (eq.symm.trans fetch)
  exact small

theorem LocalPrefix.trace (localRun : LocalPrefix P base s n cells d)
    (runZ : run P n s = PMF.pure z) : ∃ q ops, PriceTrace P s z n q ops := by
  induction n generalizing s with
  | zero =>
    have eq : s = z := ExpLoop.same_state runZ
    exact ⟨fun _ => s, fun _ => .halt, rfl, eq,
      fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨live, _, _, op, fetch, ok, _⟩ :=
      localRun 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s op
    have first := ok.step_eq live fetch
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      change (step P s).bind (run P j) = _
      rw [first, PMF.pure_bind]
    have tail : LocalPrefix P base u n cells d := by
      intro j hj y hy
      exact localRun (j+1) (by omega) y (by rwa [split])
    rw [split] at runZ
    obtain ⟨v, ops, t⟩ := ih tail runZ
    refine ⟨fun j => Nat.casesOn j s v, fun j => Nat.casesOn j op ops, rfl, t.finish,
      ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      · rw [split]
        exact t.path j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      · exact t.fetch j (by omega)
    · rintro (_ | j) hj
      · exact t.start
      · exact t.next j (by omega)

end CVPRelease.ScalarLoop
