import ExactCVP.ReleaseForestArgsResources
import ExactCVP.ReleaseForestArgsContinue
import ExactCVP.ReleaseForestArgsOutputs

/-!
# Entry and return without a supplied logical descriptor

The logical argument tuple is read back from the eight signed memory words.
No precomputed values or scratch predicates occur in the entry condition.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- Specification of the existing raw ports. The lower bound on the
current rank follows from the depth conditions. -/
structure Raw (m : ℕ → ℤ) : Prop where
  original : 0 < m 140
  split : 0 ≤ m 142
  room : 15*m 142 ≤ m 141
  exponent : 0 ≤ m 143
  index : 0 ≤ m 144
  confidence : 0 ≤ m 145
  high : 256 < m 146
  mode : m 147 = 0 ∨ m 147 = 1

/-- Logical decoding for the execution theorem. The code itself reads
the registers directly and does not run a separate validation pass. -/
def decode (m : ℕ → ℤ) : Args :=
  ⟨(m 140).toNat, (m 141).toNat, (m 142).toNat, (m 143).toNat,
    (m 144).toNat, (m 145).toNat, (m 146).toNat, decide (m 147 = 1)⟩

variable {m : Mem} {x : Args} {P : Program} {s z : State}

theorem Raw.valid (h : Raw m) : (decode m).Valid := by
  have := h.original
  have := h.split
  have := h.room
  simp only [Args.Valid, decode]
  omega

theorem Raw.free (h : Raw m) : 256 < (decode m).f := by
  have := h.high
  change 256 < (m 146).toNat
  omega

theorem Raw.input (h : Raw m) : Input (decode m) m := by
  have := h.original
  have := h.split
  have := h.room
  have := h.high
  constructor
  · exact (Int.toNat_of_nonneg (by omega : 0 ≤ m 140)).symm
  · exact (Int.toNat_of_nonneg (by omega : 0 ≤ m 141)).symm
  · exact (Int.toNat_of_nonneg h.split).symm
  · exact (Int.toNat_of_nonneg h.exponent).symm
  · exact (Int.toNat_of_nonneg h.index).symm
  · exact (Int.toNat_of_nonneg h.confidence).symm
  · exact (Int.toNat_of_nonneg (by omega : 0 ≤ m 146)).symm
  · rcases h.mode with zero | one <;> simp [decode, *]

theorem Input.raw (a : Input x m) (v : x.Valid) (hf : 256 < x.f) : Raw m := by
  have hn := v.1
  have hd := v.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.rank]; omega
  · rw [a.depth]; omega
  · rw [a.depth, a.current]; omega
  · rw [a.exponent]; omega
  · rw [a.index]; omega
  · rw [a.confidence]; omega
  · rw [a.pointer]; omega
  · rw [a.mode]; cases x.aux <;> decide

theorem Input.decode_eq (a : Input x m) : decode m = x := by
  cases x with
  | mk n l d e i b f aux =>
    simp only [decode, a.rank, a.current, a.depth, a.exponent, a.index, a.confidence,
      a.pointer, a.mode, Int.toNat_natCast]
    cases aux <;> rfl

theorem raw_iff : Raw m ↔ ∃ x, x.Valid ∧ 256 < x.f ∧ Input x m :=
  ⟨fun h => ⟨_, h.valid, h.free, h.input⟩, fun ⟨_, v, hf, a⟩ => a.raw v hf⟩

theorem install_runs (h : Raw m) :
    Runs (window (decode m)) text m (ticks (decode m)) writes (Handoff (decode m) m) :=
  handoff_runs (room _) h.valid h.free h.input

/-- All costs, frame and handoff facts at the same physical return. -/
structure Installed (P : Program) (s z : State) : Prop where
  raw : Raw s.mem
  returned : Returned P s (decode s.mem) z
  handoff : Handoff (decode s.mem) s.mem z.mem
  well : WellFormed z
  peak : z.peak ≤ max s.peak (space s.mem) + 2 * (z.time - s.time)
  frontier : bits (z.mem 113) ≤ 24*(decode s.mem).scale+1
  time : z.time ≤ s.time + 139904 * (meter (decode s.mem) s.pc)^3

theorem Installed.resume (h : Installed P s z) (fuel : ℕ) :
    run P (ticks (decode s.mem) + fuel) s = run P fuel z := h.returned.resume fuel

theorem Installed.runs (h : Installed P s z) :
    let x := decode s.mem
    Runs (window x) text s.mem (ticks x) writes (Handoff x s.mem) :=
  ⟨z.mem, _, h.returned.steps, le_rfl, h.handoff, h.returned.frame, h.returned.pre⟩

/-- The actual memory at every supported prefix agrees with the caller at
all high words and retains its original raw descriptor. -/
theorem Installed.prefixes (h : Installed P s z) {k : ℕ} {u : State}
    (hk : k ≤ ticks (decode s.mem)) (hu : u ∈ (run P k s).support) :
    u.halted = false ∧ u.time ≤ s.time + timeBudget (decode s.mem) s.pc ∧
    u.peak ≤ max s.peak (space s.mem) + 2*timeBudget (decode s.mem) s.pc ∧
    SameOutside writes s.mem u.mem ∧ decode u.mem = decode s.mem ∧
    ∀ i, 256 < i → u.mem i = s.mem i := by
  obtain ⟨live, time, fr, high⟩ := h.returned.prefixes hk hu
  obtain ⟨t, ht, tail⟩ := run_support_extend P s u hk hu
  rw [h.returned.law, PMF.mem_support_pure_iff] at ht
  subst t
  have pt := (FasterSVP.RAM.run_mono P _ u z tail).2
  have peak := h.peak
  have clock := h.returned.time
  have raw := h.raw.input.frame fr (by intro i lo hi; rw [mem_writes]; omega)
  exact ⟨live, time, by omega, fr, raw.decode_eq, high⟩

theorem install_uniform (live : s.halted = false) (raw : Raw s.mem) :
    ∃ z, ∀ P, At P s.pc (image s.pc) → Installed P s z := by
  obtain ⟨u, host⟩ := uniform live raw.valid raw.input
  refine ⟨u, ?_⟩
  intro P code
  have h := host P code
  obtain ⟨well, peak⟩ := h.space_bound code live
  exact ⟨raw, h, h.handoff raw.valid raw.free, well, peak, h.result.toHeader.frontier_bits,
    h.time.trans (Nat.add_le_add_left (cubic _ _) _)⟩

end CVPRelease.ForestArgs
