import ExactCVP.ReleaseForestArgsReserve

/-! Exact execution, arbitrary placement and logarithmic RAM charges. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {x : Args} {W : Window} {m u : Mem}

theorem high_frame (fr : SameOutside writes m u) (i : ℕ) (hi : 256 < i) :
    u i = m i := fr i (by rw [mem_writes]; omega)

theorem high_words {p : ℕ} {xs : List ℤ} (fr : SameOutside writes m u)
    (hp : 256 < p) (h : WordsAt m p xs) : WordsAt u p xs :=
  fun i => (high_frame fr _ (by omega)).trans (h i)

theorem exact_run (r : Room x W) (v : x.Valid) (a : Input x m) :
    Exact W text m (ticks x) writes (Live x) := by
  apply (setup_exact r v a).join
  intro s _ ready
  apply (shape_exact r v ready).join
  intro t ft shape
  have atT := ready.frame ft (by simp [shapeWrites]; intros; omega)
  apply (power_exact r v atT).join
  intro z fz powers
  have atZ := atT.power_frame fz
  have sz : Shape x z :=
    ⟨(fz 100 (by decide)).trans shape.split, (fz 101 (by decide)).trans shape.suffix,
      (fz 102 (by decide)).trans shape.inner, (fz 118 (by decide)).trans shape.base⟩
  apply (finish_exact r atZ powers sz).lift (Finset.Subset.refl _)
  intro y fy out
  have atY := atZ.frame fy (by simp [finishWrites]; intros; omega)
  exact ⟨atY, ⟨(fy 100 (by decide)).trans sz.split, (fy 101 (by decide)).trans sz.suffix,
    (fy 102 (by decide)).trans sz.inner, (fy 103 (by decide)).trans powers.records,
    (fy 116 (by decide)).trans powers.limit, atY.zero, (fy 118 (by decide)).trans sz.base,
    out.remaining, out.free⟩, (fy 21 (by decide)).trans powers.factor,
    (fy 256 (by decide)).trans powers.control⟩

theorem runs (r : Room x W) (v : x.Valid) (a : Input x m) :
    Runs W text m (ticks x) writes (Live x) := (exact_run r v a).runs

/-- No heap access is charged. The frontier is computed as data. -/
def window (x : Args) : Window := ⟨258, 258, x.width, by decide⟩

theorem room (x : Args) : Room x (window x) := by
  constructor
  · exact show 256 < 258 by decide
  · simp [window, Window.env]
    omega

theorem raw_runs (v : x.Valid) (a : Input x m) :
    Runs (window x) text m (ticks x) writes (Live x) := runs (room x) v a

/-- A cubic bound in the numerical ranks and schedule inputs and the bit
lengths of the incoming pointer and program counter. -/
def timeBudget (x : Args) (pc : ℕ) :=
  (1 + 3*(ScalarBounds.bits pc+10) + Nat.pow (x.width + (ScalarBounds.bits pc+10) + 3) 2) * (128*x.scale)

theorem address_width (pc : ℕ) : addressBits (max 258 (pc+87)) ≤ pc.size+10 := by
  change (max 258 (pc+87)).size ≤ _
  have hs : (pc+87).size ≤ pc.size+9+1 :=
    ScalarBounds.size_add (Nat.le_add_right ..)
      ((show (87:ℕ).size ≤ 9 by decide).trans (Nat.le_add_left ..))
  have hc : (258:ℕ).size ≤ 9 := by decide
  rcases max_choice 258 (pc+87) with h|h <;> rw [h] <;> omega

theorem cost_le (pc : ℕ) (x : Args) :
    (window x).unit (pc+87) * ticks x ≤ timeBudget x pc := by
  have h := address_width pc
  rw [timeBudget, ScalarBounds.bits_eq_size]
  apply Nat.mul_le_mul _ (ticks_le x)
  change 1 + 3*addressBits (max 258 (pc+87)) +
    (x.width + addressBits (max 258 (pc+87)) + 2 + 1)^2 ≤ _
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- The same return state works in every host containing this placement. -/
structure Returned (P : Program) (s : State) (x : Args) (z : State) : Prop where
  steps : Steps (window x) text s.mem z.mem (ticks x)
  pre : PrefixIn text s.mem (ticks x) writes
  frame : SameOutside writes s.mem z.mem
  span : Span (window x) (s.pc+87) P s z (ticks x)
  written : WritePrefix P s (ticks x) writes
  pc : z.pc = s.pc+87
  live : z.halted = false
  result : Live x z.mem
  time : z.time ≤ s.time + timeBudget x s.pc

variable {P : Program} {s z : State}

theorem uniform (live : s.halted = false) (v : x.Valid) (a : Input x s.mem) :
    ∃ z, ∀ P, At P s.pc (image s.pc) → Returned P s x z := by
  obtain ⟨u, path, out, fr, pre⟩ := exact_run (room x) v a
  obtain ⟨t, mem, pc, halt, cost⟩ := path s rfl
  rw [text_size] at pc
  rw [← mem] at path out fr
  refine ⟨t, ?_⟩
  intro P placed
  have span := cost P live placed (s.pc+87) (by rw [text_size])
  exact ⟨path, pre, fr, span, pre P s rfl live placed, pc, halt live, out,
    span.time.trans (Nat.add_le_add_left (cost_le _ _) _)⟩

theorem placed (code : At P s.pc (image s.pc)) (live : s.halted = false)
    (v : x.Valid) (a : Input x s.mem) : ∃ z, Returned P s x z := by
  obtain ⟨z, host⟩ := uniform live v a
  exact ⟨z, host P code⟩

namespace Returned

theorem law (h : Returned P s x z) : run P (ticks x) s = PMF.pure z := h.span.run

theorem resume (h : Returned P s x z) (fuel : ℕ) :
    run P (ticks x + fuel) s = run P fuel z := by rw [run_add, h.law, PMF.pure_bind]

theorem high (h : Returned P s x z) (i : ℕ) (hi : 256 < i) :
    z.mem i = s.mem i := high_frame h.frame i hi

theorem preserves (h : Returned P s x z) {p : ℕ} {xs : List ℤ}
    (hp : 256 < p) (stored : WordsAt s.mem p xs) : WordsAt z.mem p xs :=
  high_words h.frame hp stored

/-- The control transfers cannot escape the write frame, even transiently.
All supported intermediate states are live and within the clock budget. -/
theorem prefixes (h : Returned P s x z) {k : ℕ} {u : State} (hk : k ≤ ticks x)
    (hu : u ∈ (run P k s).support) :
    u.halted = false ∧ u.time ≤ s.time + timeBudget x s.pc ∧
    SameOutside writes s.mem u.mem ∧ (∀ i, 256 < i → u.mem i = s.mem i) := by
  have fr := h.written.frame k hk u hu
  obtain ⟨t, ht, tail⟩ := run_support_extend P s u hk hu
  rw [h.law, PMF.mem_support_pure_iff] at ht
  subst t
  refine ⟨?_, (FasterSVP.RAM.run_mono P _ u z tail).1.trans h.time, fr, high_frame fr⟩
  cases stop : u.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at tail
    exact (Bool.false_ne_true (h.live.symm.trans (tail ▸ stop))).elim

end Returned

end CVPRelease.ForestArgs
