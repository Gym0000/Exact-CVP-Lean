import ExactCVP.ReleaseHashBlockLoop

/-!
# Returning library contract, arbitrary placement and charged time

The input and output intervals determine a sufficient window. The program
also works in a larger caller window. Neither version uses the window's
packet pointer or asks for a heap allocation.
-/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

/-- Ordinary unsigned bounds for descriptor naturals and entries, and a
magnitude bound for the signed test. The dimension bound follows from fit. -/
theorem Widths.of_lt (fit : N ≤ P) (p : P < 2^B) (d : D < 2^B) (mul : r < 2^B)
    (sh : 2^l < 2^B) (t : target < 2^B) (s : rhs.natAbs < 2^B) (data : Fits x B) :
    Widths x P D r l target rhs B :=
  ⟨Nat.size_le.mpr (fit.trans_lt p), Nat.size_le.mpr p, Nat.size_le.mpr d, Nat.size_le.mpr mul,
    Nat.size_le.mpr sh, Nat.size_le.mpr t, Nat.size_le.mpr s, data⟩

/-- No auxiliary high addresses. The exclusive end is the larger of the
two ends and the payload contribution is exactly 11B + 1 bits. -/
def window (N P base dst B : ℕ) : Window :=
  ⟨258, max (base+3*(N*N)) (dst+OutStream.zwtCount P), width B, by decide⟩

theorem layout_window (src : 256 < base) (out : 256 < dst)
    (sep : Disjoint (rg base (3*(N*N))) (rg dst (OutStream.zwtCount P))) :
    Layout (window N P base dst B) N P base dst :=
  ⟨src, out, le_max_left .., le_max_right .., sep⟩

/-- Full ABI with a final frame and physical write prefix in the library contract. -/
theorem program_runs (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    Runs W program m (ticks P) (writes dst P) (Complete hN x P base dst D r l target rhs) := by
  obtain ⟨_, path, out⟩ := program_exact hN hp fit hd enc req lay h hw
  exact path.runs out

/-- Direct integer-field interface for any signed test and multiplier.
Membership of the test in an AVW target list is unnecessary. -/
theorem fields_runs (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    Runs W program m (23+46*P^2) (writes dst P)
      (fun u => BlockABI.Fields u dst (input hN x P D r l target rhs)) := by
  rw [← ticks_eq]
  exact (program_runs hN hp fit hd enc req lay h hw).result fun _ _ done => done.fields

/-- A window and an asymptotic step budget derived from raw interval and width bounds. -/
theorem runs_of_bounds (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (src : 256 < base) (out : 256 < dst)
    (sep : Disjoint (rg base (3*(N*N))) (rg dst (OutStream.zwtCount P)))
    (p : P < 2^B) (d : D < 2^B) (mul : r < 2^B) (sh : 2^l < 2^B)
    (t : target < 2^B) (s : rhs.natAbs < 2^B) (data : Fits x B) :
    Runs (window N P base dst B) program m (46*(1+P^2)) (writes dst P)
      (fun u => BlockABI.Fields u dst (input hN x P D r l target rhs) ∧
        BlockABI.Encoded u base x ∧ BlockABI.Request u N P base dst D r l target rhs ∧
        u 204 = m 204 ∧ (∀ i : ℕ, 210 ≤ i → i ≤ 255 → u i = m i) ∧
        ∀ i : ℕ, 256 < i → i ∉ rg dst (OutStream.zwtCount P) → u i = m i) := by
  have lay := layout_window (B := B) src out sep
  have h := Widths.of_lt fit p d mul sh t s data
  apply (program_runs hN hp fit hd enc req lay h le_rfl).mono (Finset.Subset.refl _) (ticks_le P)
  exact fun _ fr done => ⟨done.fields, done.encoded, done.request, preserved fr out⟩

/-- The exact fuel is shared by the steps and all write-prefix witnesses. -/
theorem program_prefix (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    PrefixIn program m (ticks P) (writes dst P) ∧
    ∃ u, Steps W program m u (ticks P) ∧ SameOutside (writes dst P) m u ∧
      BlockABI.Fields u dst (input hN x P D r l target rhs) := by
  obtain ⟨u, path, done⟩ := program_exact hN hp fit hd enc req lay h hw
  exact ⟨path.writes, u, path.steps, path.frame, done.fields⟩

/-- Resolve the two loop transfers at the actual entry PC. -/
def code (pc : ℕ) : Program := fragment ctl (lowered program) pc

theorem code_length (pc : ℕ) : (code pc).length = 68 :=
  (fragment_length ..).trans program_size

/-- The final state and number of executed instructions are independent
of the caller's subsequent choice of a price limit. -/
structure Placed (W : Window) (H : Program) (s v : State) (dst P : ℕ) : Prop where
  pc : v.pc = s.pc + 68
  live : v.halted = false
  targets : WritePrefix H s (ticks P) (writes dst P)
  span : ∀ L, s.pc + 68 ≤ L → Span W L H s v (ticks P)

variable {H : Program} {s v : State}

theorem program_placed (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded s.mem base x)
    (req : BlockABI.Request s.mem N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ v, Placed W H s v dst P ∧ Complete hN x P base dst D r l target rhs v.mem := by
  obtain ⟨u, path, done⟩ := program_exact hN hp fit hd enc req lay h hw
  obtain ⟨v, mem, pc, running, spans⟩ := path.steps s rfl
  exact ⟨v, ⟨pc, running live, path.writes H s rfl live here, spans H live here⟩, mem.symm ▸ done⟩

theorem Placed.run_eq (h : Placed W H s v dst P) : run H (ticks P) s = PMF.pure v :=
  (h.span _ le_rfl).run

theorem Placed.resume (h : Placed W H s v dst P) {fuel : ℕ} (enough : ticks P ≤ fuel) :
    run H fuel s = run H (fuel - ticks P) v := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, h.run_eq, PMF.pure_bind]

theorem Placed.frame (h : Placed W H s v dst P) {j : ℕ} (hj : j ≤ ticks P)
    {z : State} (hz : z ∈ (run H j s).support) : SameOutside (writes dst P) s.mem z.mem :=
  h.targets.frame j hj z hz

/-- At every supported prefix the source, wire pointer and vote registers
still have their entry values. This also covers the compiler transfers. -/
theorem Placed.kept (h : Placed W H s v dst P) (lay : Layout W N P base dst)
    {j : ℕ} (hj : j ≤ ticks P) {z : State} (hz : z ∈ (run H j s).support) :
    z.mem 204 = s.mem 204 ∧ (∀ i : ℕ, 210 ≤ i → i ≤ 255 → z.mem i = s.mem i) ∧
    (∀ i ∈ rg base (3*(N*N)), z.mem i = s.mem i) ∧
    ∀ i : ℕ, 256 < i → i ∉ rg dst (OutStream.zwtCount P) → z.mem i = s.mem i := by
  have fr := h.frame hj hz
  obtain ⟨wire, vote, high⟩ := preserved fr lay.dstLow
  exact ⟨wire, vote, fun i hi => fr i (lay.protect (mem_rg.mp hi).1 (mem_rg.mp hi).2), high⟩

/-- The library charges each instruction by the address allowance and
the product bound on operand sizes. -/
def charge (hi L B P : ℕ) : ℕ :=
  let A := addressBits (max hi L)
  (1 + 3*A + (11*B+1+A+3)^2) * (23+46*P^2)

theorem charge_eq (N P base dst B L : ℕ) :
    (window N P base dst B).unit L * ticks P =
      charge (window N P base dst B).hi L B P := by
  rw [ticks_eq]
  rfl

/-- Arbitrary placement with a concrete time polynomial and operand bound.
The window is selected solely from the descriptor intervals and B. -/
theorem charged_placed (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded s.mem base x)
    (req : BlockABI.Request s.mem N P base dst D r l target rhs)
    (src : 256 < base) (out : 256 < dst)
    (sep : Disjoint (rg base (3*(N*N))) (rg dst (OutStream.zwtCount P)))
    (h : Widths x P D r l target rhs B) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) (L : ℕ) (limit : s.pc+68 ≤ L) :
    let hi := max (base+3*(N*N)) (dst+OutStream.zwtCount P)
    ∃ v, run H (ticks P) s = PMF.pure v ∧ v.pc = s.pc+68 ∧ v.halted = false ∧
      Complete hN x P base dst D r l target rhs v.mem ∧
      LinkedBounds.PrefixBounds H s (ticks P) hi (11*B+1+addressBits (max hi L)+2) ∧
      v.time ≤ s.time + charge hi L B P ∧ WritePrefix H s (ticks P) (writes dst P) ∧
      ∀ j ≤ ticks P, ∀ z ∈ (run H j s).support, SameOutside (writes dst P) s.mem z.mem := by
  let lay := layout_window (B := B) src out sep
  obtain ⟨v, path, done⟩ := program_placed hN hp fit hd enc req lay h le_rfl live here
  have span := path.span L limit
  have cost := span.time
  rw [charge_eq] at cost
  exact ⟨v, span.run, path.pc, path.live, done, span.prefix, cost,
    path.targets, fun _ hj _ hz => path.frame hj hz⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.code
#print axioms CVPRelease.HashBlock.fields_runs
#print axioms CVPRelease.HashBlock.runs_of_bounds
#print axioms CVPRelease.HashBlock.program_prefix
#print axioms CVPRelease.HashBlock.program_placed
#print axioms CVPRelease.HashBlock.charged_placed
