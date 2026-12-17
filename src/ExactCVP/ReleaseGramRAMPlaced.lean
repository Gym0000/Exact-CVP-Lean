import ExactCVP.ReleaseGramRAMProject

/-! # Live placement in a caller and actual log cost -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- One deterministic return, valid for every price limit covering the code.
The prefix certificates concern actual writes in the caller, including 256. -/
structure Placed (W : Window) (P : Prog) (s u : RamState) (t : Text) (k : ℕ)
    (E : Finset ℕ) (post : Mem → Prop) : Prop where
  pc : u.pc = s.pc + (lowered t).size
  live : u.halted = false
  result : post u.mem
  frame : SameOutside E s.mem u.mem
  targets : WritePrefix P s k E
  span : ∀ L, s.pc + (lowered t).size ≤ L → Span W L P s u k

variable {W : Window} {P : Prog} {s u : RamState} {t : Text} {k L : ℕ}
  {E : Finset ℕ} {post : Mem → Prop}

theorem place {a : Mem} (path : ExactRun W t s.mem a k E) (out : post a)
    (live : s.halted = false) (here : At P s.pc (code t s.pc)) :
    ∃ u, Placed W P s u t k E post := by
  obtain ⟨u, mem, pc, running, spans⟩ := path.steps s rfl
  subst a
  exact ⟨u, pc, running live, out, path.frame, path.writes P s rfl live here, spans P live here⟩

namespace Placed

theorem run_eq (h : Placed W P s u t k E post) : ramRun P k s = PMF.pure u :=
  (h.span _ le_rfl).run

theorem resume (h : Placed W P s u t k E post) {fuel : ℕ} (enough : k ≤ fuel) :
    ramRun P fuel s = ramRun P (fuel-k) u := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, LinftySVP.Algorithm.run_add, h.run_eq, PMF.pure_bind]

theorem frame_at (h : Placed W P s u t k E post) {i : ℕ} (hi : i ≤ k)
    {z : RamState} (hz : z ∈ (ramRun P i s).support) : SameOutside E s.mem z.mem :=
  h.targets.frame i hi z hz

theorem live_at (h : Placed W P s u t k E post) {i : ℕ} (hi : i ≤ k)
    {z : RamState} (hz : z ∈ (ramRun P i s).support) : z.halted = false := by
  by_contra wrong
  have stop : z.halted = true := Bool.eq_true_of_not_eq_false wrong
  have later : z ∈ (ramRun P k s).support := by
    rw [← Nat.add_sub_of_le hi, LinftySVP.Algorithm.run_add]
    apply (PMF.mem_support_bind_iff ..).mpr
    exact ⟨z, hz, by rw [LinftySVP.Algorithm.run_halted P _ z stop]; simp⟩
  rw [h.run_eq, PMF.mem_support_pure_iff] at later
  exact wrong (later.symm ▸ h.live)

theorem time_bound (h : Placed W P s u t k E post) (limit : s.pc + (lowered t).size ≤ L) :
    u.time ≤ s.time + W.unit L * k := (h.span L limit).time

/-- Expand the actual instruction price, including the program address. -/
theorem log_cost (h : Placed W P s u t k E post) (limit : s.pc + (lowered t).size ≤ L) :
    u.time ≤ s.time +
      (1 + 3*addrBits (max W.hi L) + (W.width + addrBits (max W.hi L) + 3)^2) * k :=
  h.time_bound limit

theorem peak_bound (h : Placed W P s u t k E post) (limit : s.pc + (lowered t).size ≤ L)
    (wf : LinftySVP.Algorithm.WellFormed s) :
    u.peak ≤ s.peak + 2 * (W.unit L * k) := by
  have member : u ∈ (ramRun P k s).support := by rw [h.run_eq]; simp
  have := h.time_bound limit
  have := peak_le_initial_plus_twice_elapsed P k s u wf member
  omega

end Placed

#print axioms Placed.log_cost
#print axioms Placed.frame_at
#print axioms Placed.live_at

variable {p q r m w : ℕ} {v x y : Column m} {d e : ℤ}

theorem dot_placed (lay : DotLayout W p q m) (input : DotInput p q v x s.mem)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (dotProgram s.pc)) :
    ∃ u, Placed W P s u dotText (dotTicks m) dotWrites (DotResult s.mem p q w v x) := by
  obtain ⟨_, path, post⟩ := dot_exact lay input hv hx (dot_fits lay.dim width)
  exact place path post live here

theorem diagonal_placed (lay : DotLayout W p q m) (input : DotInput p q v x s.mem)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (diagonalProgram s.pc)) :
    ∃ u, Placed W P s u diagonalText (diagonalTicks m) diagonalWrites
      (DiagonalResult s.mem p q w v x) := by
  obtain ⟨_, path, post⟩ := diagonal_exact lay input hv hx (dot_fits lay.dim width)
  exact place path post live here

theorem project_placed_wide (lay : Layout W p q r m) (input : Input p q r d e v x y s.mem)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (projectProgram s.pc)) :
    ∃ u, Placed W P s u projectText (projectTicks m) (projectWrites r m)
      (Result s.mem p q r w d e v x y) := by
  obtain ⟨_, path, post⟩ := project_exact lay input hd he hv hx hy
    (project_fits lay.toDotLayout.dim width)
  exact place path post live here

/-- At every reachable prefix the caller's descriptors and both read-only
columns agree with their entry values. -/
theorem project_placed (lay : Layout W p q r m) (input : Input p q r d e v x y s.mem)
    (_pos : 0 < d) (hd : ramBits d ≤ w) (he : ramBits e ≤ w)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (projectProgram s.pc)) :
    ∃ u, Placed W P s u projectText (projectTicks m) (projectWrites r m)
      (Result s.mem p q r w d e v x y) ∧ u.pc = s.pc+32 ∧
      (∀ L, s.pc+32 ≤ L → u.time ≤ s.time + W.unit L * (23*m+11)) ∧
      ∀ i ≤ projectTicks m, ∀ z ∈ (ramRun P i s).support,
        SameOutside (projectWrites r m) s.mem z.mem ∧ Kept s.mem z.mem ∧
        RowAt z.mem p v ∧ RowAt z.mem q x := by
  obtain ⟨u, h⟩ := project_placed_wide lay input hd (he.trans (word_le_dot w m))
    hv hx hy width live here
  refine ⟨u, h, h.pc, ?_, ?_⟩
  · intro L limit
    rw [← (tick_counts m).2.2.1]
    exact h.time_bound limit
  · intro i hi z hz
    have fr := h.frame_at hi hz
    exact ⟨fr, lay.abi fr, keep_row lay.pLow lay.pivotFree fr input.vs,
      keep_row lay.qLow lay.originalFree fr input.xs⟩

/-- Expose the transition between the two passes in the original host.
The first may not alter y, the second may not alter 220. -/
theorem project_split (lay : Layout W p q r m) (input : Input p q r d e v x y s.mem)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (projectProgram s.pc)) :
    ∃ a u, Placed W P s a dotText (dotTicks m) dotWrites (DotResult s.mem p q w v x) ∧
      Input p q r d e v x y a.mem ∧
      Placed W P a u blendText (blendTicks m) (blendWrites r m)
        (BlendInv p q r d e (dot v x) v x y 0) ∧
      ramRun P (projectTicks m) s = PMF.pure u ∧ RowAt u.mem r (project d e v x y) := by
  obtain ⟨a, first⟩ := dot_placed lay.toDotLayout input.toDotInput hv hx (by omega) live here.first
  have mid := input.keep lay first.frame
  obtain ⟨b, path, done, _⟩ := blend_exact lay mid first.result.value hd he (dot_bits hv hx)
    hv hy (project_fits lay.toDotLayout.dim width)
  have tail : At P a.pc (code blendText a.pc) := by rw [first.pc]; exact here.second
  obtain ⟨u, last⟩ := place (post := BlendInv p q r d e (dot v x) v x y 0)
    path done first.live tail
  refine ⟨a, u, first, mid, last, ?_, ?_⟩
  · rw [projectTicks, LinftySVP.Algorithm.run_add, first.run_eq, PMF.pure_bind, last.run_eq]
  · rw [← mixed_end]
    exact last.result.input.ys

#print axioms dot_placed
#print axioms diagonal_placed
#print axioms project_placed
#print axioms project_split

end CVPRelease.GramRAM
