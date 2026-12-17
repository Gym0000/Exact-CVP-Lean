import ExactCVP.ReleaseAttemptImage

/-!
# Data bounds independent of the caller's PC

The unpadded fragment at zero returns live, so every earlier fetch is
inside that fragment. Relocation preserves the memory at each step,
even though the clocks may differ because jump targets are priced.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned DirectPrefix PriceTrace direct relocate)
open ScalarBounds (ratBits)

variable {P F : Program} {s z v : State} {d n base : ℕ}

private theorem live_fetch (live : s.halted = false) (path : run F (n+1) s = PMF.pure z)
    (endLive : z.halted = false) : ∃ i, F[s.pc]? = some i := by
  cases fetch : F[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step F s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    change (step F s).bind (run F n) = _ at path
    rw [stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    rw [← ExpLoop.same_state path] at endLive
    contradiction

/-- Transfer the operand bounds of an entire direct program to a caller
that contains its relocated image. Arbitrary caller suffixes are allowed. -/
theorem relocate_prefix (ok : F.all direct = true) (code : At P base (F.map (relocate base)))
    (a : Aligned base s v) (path : run F n s = PMF.pure z) (endLive : z.halted = false)
    (bounds : LinkedBounds.PrefixBounds F s n 258 d) : DirectPrefix P v n d := by
  induction n generalizing s v with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨i, fetch⟩ := live_fetch a.left path endLive
    have op := List.all_eq_true.mp ok i (List.mem_of_getElem? fetch)
    have hit : P[v.pc]? = some (relocate base i) := by
      have pos : s.pc < F.length := (List.getElem?_eq_some_iff.mp fetch).choose
      rw [a.pc, code s.pc (by simpa using pos), List.getElem?_map, fetch]
      rfl
    have next := GaussRAM.direct_step op a.left fetch
    have next' := GaussRAM.direct_step (GaussRAM.direct_relocate base op) a.right hit
    have split (A : Program) (x : State) (j : ℕ) :
        run A (j+1) x = (step A x).bind (run A j) := rfl
    rintro (_ | j) hj y hy
    · obtain rfl : y = v := (PMF.mem_support_pure_iff _ _).mp hy
      refine ⟨a.right, _, hit, GaussRAM.direct_relocate base op, ?_⟩
      rw [a.mem]
      exact GaussRAM.bounds_relocate base (bounds 0 (Nat.succ_pos _) s
        ((PMF.mem_support_pure_iff _ _).mpr rfl) a.left i fetch)
    · rw [split, next, PMF.pure_bind] at path
      rw [split, next', PMF.pure_bind] at hy
      apply ih (a.advance i) path _ j (Nat.lt_of_succ_lt_succ hj) y hy
      intro l hl x hx
      apply bounds (l+1) (Nat.succ_lt_succ hl) x
      rwa [split, next, PMF.pure_bind]

/-- At zero the program length and all register addresses fit in nine
bits. Remove the environment's address allowance to bound data alone. -/
theorem direct_prefix {q c : ℚ} {w p i u : ℕ} (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    DirectPrefix P s (steps q c p i u) (width (w+p)) := by
  let W := ExpLoop.window (width (w+p) - 11)
  have size : 11 ≤ width (w+p) := by have := small_le (w+p); omega
  have env : (W.env 135).width = width (w+p) := by
    have nine : Nat.size 258 = 9 :=
      Nat.le_antisymm (Nat.size_le.mpr (by decide))
        (show 8 < Nat.size 258 from Nat.lt_size.mpr (by decide))
    change width (w+p) - 11 + Nat.size 258 + 2 = width (w+p)
    rw [nine]
    omega
  have wide : width (w+p) ≤ (W.env 0).width := env.ge
  obtain ⟨_, path, _⟩ := exact_of_width (ExpLoop.window_room _) wide a r hq hp hw hc hi hu
  obtain ⟨v, _, _, running, all⟩ := path (init s.mem) rfl
  let F := fragment ctl (lowered text) 0
  have ref := all F rfl (At.self F) 135 (by change 0+135 ≤ 135; decide)
  have bound := ref.prefix
  rw [env] at bound
  have placed : At P s.pc (F.map (relocate s.pc)) := by
    unfold F
    rw [← GaussRAM.fragment_shift, Nat.add_zero]
    exact code
  exact relocate_prefix (s := init s.mem) (direct_image 0) placed
    ⟨rfl, rfl, rfl, live⟩ ref.run (running rfl) bound

/-- A dirty word is charged in the original space until replaced.
Thereafter every replacement has magnitude width at most 2d + 1. -/
theorem peak_bound {states : ℕ → State} {ops : ℕ → Instr}
    (t : PriceTrace P s z n states ops) (data : DirectPrefix P s n d)
    (wr : WritePrefix P s n writes) :
    z.peak ≤ max s.peak (space s.mem + 24*(2*d+11)) := by
  have changed (j : ℕ) (hj : j ≤ n) (a : ℕ) :
      (states j).mem a = s.mem a ∨ bits ((states j).mem a) ≤ 2*d+1 := by
    induction j with
    | zero => rw [t.start]; exact Or.inl rfl
    | succ j ih =>
      obtain ⟨_, i, fetch, ok, bound⟩ := data j hj (states j) (t.support (by omega))
      obtain rfl := Option.some.inj (fetch.symm.trans (t.fetch j hj))
      rw [t.next j hj]
      rcases GaussRAM.written_bits ok bound (states j).pc a with same | small
      · change ((ops j).exec (states j).pc (states j).mem).2 a = _ ∨
          bits (((ops j).exec (states j).pc (states j).mem).2 a) ≤ _
        rw [same]
        exact ih (by omega)
      · exact Or.inr small
  have size (j : ℕ) (hj : j ≤ n) : space (states j).mem ≤ space s.mem + 24*(2*d+11) := by
    rw [← writes_card]
    apply ExpLoop.space_changes (d := 2*d+1)
    intro a
    by_cases hit : a ∈ writes
    · rcases changed j hj a with same | small
      · exact Or.inl same
      · refine Or.inr ⟨hit, ?_, small⟩
        rw [mem_writes] at hit
        exact Nat.size_le_size (show a ≤ 256 by omega)
    · exact Or.inl (wr.frame j hj _ (t.support hj) a hit)
  suffices ∀ j ≤ n, (states j).peak ≤ max s.peak (space s.mem + 24*(2*d+11)) by
    rw [← t.finish]
    exact this n le_rfl
  intro j hj
  induction j with
  | zero => rw [t.start]; exact le_max_left ..
  | succ j ih =>
    have current := size (j+1) hj
    rw [t.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

end CVPRelease.Attempt
