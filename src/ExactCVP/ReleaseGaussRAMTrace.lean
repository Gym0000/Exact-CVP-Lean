import ExactCVP.ReleaseGaussRAMExact

/-!
# Placement-independent data bounds

The RAM price depends on the physical position of the caller. Data
addresses and values do not. Compare each prefix with the same code at
zero, where the whole image fits inside the address window. Only the
jump targets are relocated. The two executions have identical memories
but may have different clocks.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open LinftySVP.WordRAM.Compiler

/-- Relocation of a single instruction of a fragment originally at zero. -/
def relocate (base : ℕ) : Instr → Instr
  | .jmpPos r t => .jmpPos r (base+t)
  | op => op

/-- The instruction forms used by the compiled coin. -/
def direct : Instr → Bool
  | .const .. | .add .. | .sub .. | .mul .. | .ediv .. | .jmpPos .. => true
  | _ => false

noncomputable def image : Program := fragment ctl (lowered text) 0

theorem fragment_shift (base : ℕ) (t : Stmt) (p : ℕ) :
    fragment ctl t (base+p) = (fragment ctl t p).map (relocate base) := by
  induction t generalizing p with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb =>
    rw [fragment_seq, fragment_seq, List.map_append, Nat.add_assoc, ha, hb]
  | ifPos r a b ha hb =>
    simp only [fragment_ifPos, List.map_append, List.map_cons, List.map_nil,
      Nat.add_assoc, ha, hb, relocate]
  | whilePos r b hb =>
    simp only [fragment_whilePos, List.map_append, List.map_cons, List.map_nil,
      Nat.add_assoc, hb, relocate]

theorem image_at (base : ℕ) :
    fragment ctl (lowered text) base = image.map (relocate base) :=
  fragment_shift base _ 0

private theorem direct_seq {a b : Text}
    (ha : ∀ p, (fragment ctl (lowered a) p).all direct = true)
    (hb : ∀ p, (fragment ctl (lowered b) p).all direct = true) (p : ℕ) :
    (fragment ctl (lowered (.seq a b)) p).all direct = true := by
  change (fragment ctl (.seq (lowered a) (lowered b)) p).all direct = true
  rw [fragment_seq, List.all_append, ha, hb]
  rfl

theorem image_direct : image.all direct = true := by
  have pass : ∀ p, (fragment ctl (lowered AtanLoop.atanText) p).all direct = true := fun _ => rfl
  have pi : ∀ p, (fragment ctl (lowered AtanLoop.piText) p).all direct = true := by
    apply direct_seq (fun _ => rfl)
    apply direct_seq pass
    apply direct_seq (fun _ => rfl)
    exact direct_seq pass (fun _ => rfl)
  have active : ∀ p, (fragment ctl (lowered activeText) p).all direct = true := by
    apply direct_seq (fun _ => rfl)
    apply direct_seq pi
    exact direct_seq (fun _ => rfl) (fun _ => rfl)
  unfold image text
  apply direct_seq (fun _ => rfl)
  intro p
  change (fragment ctl (.ifPos 20 (lowered activeText) (lowered zeroText)) p).all direct = true
  rw [fragment_ifPos, List.all_append, active]
  rfl

theorem direct_step {P : Program} {s : State} {i : Instr} (ok : direct i = true)
    (live : s.halted = false) (fetch : P[s.pc]? = some i) :
    step P s = PMF.pure (deterministicState s i) := by
  apply step_deterministic P s i live fetch
  · intro eq
    rw [eq] at ok
    cases ok
  · intro r eq
    rw [eq] at ok
    cases ok

theorem direct_relocate (base : ℕ) {i : Instr} (h : direct i = true) :
    direct (relocate base i) = true := by cases i <;> exact h

theorem bounds_relocate {i : Instr} {cells d : ℕ} {m : Memory}
    (base : ℕ) (h : InstructionBounds cells d m i) :
    InstructionBounds cells d m (relocate base i) := by cases i <;> exact h

structure Aligned (base : ℕ) (u v : State) : Prop where
  pc : v.pc = base + u.pc
  mem : v.mem = u.mem
  left : u.halted = false
  right : v.halted = false

variable {base d n : ℕ} {P : Program} {s z u v : State}

private theorem run_more (p : Program) (i : ℕ) (q : State) :
    run p (i+1) q = (step p q).bind (run p i) := rfl

theorem Aligned.advance (a : Aligned base u v) (i : Instr) :
    Aligned base (deterministicState u i) (deterministicState v (relocate base i)) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · cases i <;> simp [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate, a.pc, a.mem, Nat.add_assoc, apply_ite (base + ·)]
  · cases i <;> simp [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate, a.mem]

/-- A live return of the unpadded image precludes any earlier fetch
outside it. Off-image execution would halt permanently. -/
theorem fetch_image (live : u.halted = false) (path : run image (n+1) u = PMF.pure z)
    (running : z.halted = false) :
    ∃ i, image[u.pc]? = some i ∧ direct i = true := by
  cases fetch : image[u.pc]? with
  | some i =>
    exact ⟨i, rfl, List.all_eq_true.mp image_direct i (List.mem_of_getElem? fetch)⟩
  | none =>
    have stop : step image u = PMF.pure {u with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [run_more, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at running
    contradiction

/-- Every instruction actually fetched in the caller is direct and has
the same data bounds as its counterpart at zero. -/
theorem transfer_bounds (code : At P base (image.map (relocate base)))
    (a : Aligned base u v) (path : run image n u = PMF.pure z) (running : z.halted = false)
    (bound : LinkedBounds.PrefixBounds image u n 258 d) :
    ∀ j < n, ∀ q ∈ (run P j v).support, q.halted = false ∧
      ∃ i, P[q.pc]? = some i ∧ direct i = true ∧ InstructionBounds 258 d q.mem i := by
  induction n generalizing u v with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨i, fetch, ok⟩ := fetch_image a.left path running
    have placed : P[v.pc]? = some (relocate base i) := by
      have pos : u.pc < image.length := List.getElem?_eq_some_iff.mp fetch |>.choose
      rw [a.pc, code u.pc (by simpa using pos), List.getElem?_map, fetch]
      rfl
    have stepU := direct_step ok a.left fetch
    have stepV := direct_step (direct_relocate base ok) a.right placed
    rintro (_ | j) hj q hq
    · obtain rfl : q = v := (PMF.mem_support_pure_iff _ _).mp hq
      refine ⟨a.right, _, placed, direct_relocate base ok, ?_⟩
      rw [a.mem]
      exact bounds_relocate base (bound 0 (by omega) u
        ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left i fetch)
    · rw [run_more, stepU, PMF.pure_bind] at path
      rw [run_more, stepV, PMF.pure_bind] at hq
      apply ih (a.advance i) path _ j (by omega) q hq
      intro k hk r hr
      apply bound (k+1) (by omega) r
      rwa [run_more, stepU, PMF.pure_bind]

/-- A fetched instruction and a magnitude bound independent of the code address. -/
def DirectPrefix (P : Program) (s : State) (n d : ℕ) : Prop :=
  ∀ j < n, ∀ q ∈ (run P j s).support, q.halted = false ∧
    ∃ i, P[q.pc]? = some i ∧ direct i = true ∧ InstructionBounds 258 d q.mem i

theorem DirectPrefix.bounds (p : DirectPrefix P s n d) :
    LinkedBounds.PrefixBounds P s n 258 d := by
  intro j hj q hq _ i fetch
  obtain ⟨_, op, h, _, bound⟩ := p j hj q hq
  obtain rfl := Option.some.inj (fetch.symm.trans h)
  exact bound

/-- At zero, all 111 instructions and jump targets fit in nine address
bits. Subtract the eleven bits added by the environment to get precisely
the polynomial bound, then transfer it to the arbitrary placement. -/
theorem direct_prefix {h w : ℕ} {x y : ℤ} (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (a : Inputs s.mem h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (bx : bits x ≤ w) (by' : bits y ≤ w) :
    DirectPrefix P s (steps h x y) (width (w+h)) := by
  let t := w+h
  let W := ExpLoop.window (width t - 11)
  have size : 11 ≤ width t := by
    unfold width
    have := small_le t
    omega
  have env : (W.env 111).width = width t := by
    have nine : Nat.size 258 = 9 :=
      Nat.le_antisymm (Nat.size_le.mpr (by decide))
        (show 8 < Nat.size 258 from Nat.lt_size.mpr (by decide))
    change width t - 11 + Nat.size 258 + 2 = width t
    rw [nine]
    omega
  have wide : width t ≤ (W.env 0).width := env.ge
  obtain ⟨m, path, _⟩ := exact_of_width (ExpLoop.window_room _) wide a hx hy bx by'
  obtain ⟨q, _, _, running, all⟩ := path (init s.mem) rfl
  have ref := all image rfl (At.self image) 111 (by change 0+111 ≤ 111; decide)
  have bound := ref.prefix
  rw [env] at bound
  rw [image_at] at code
  exact transfer_bounds (u := init s.mem) (v := s) code
    ⟨rfl, rfl, rfl, live⟩ ref.run (running rfl) bound

end CVPRelease.GaussRAM
