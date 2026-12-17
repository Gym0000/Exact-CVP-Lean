import ExactCVP.ReleaseRectSetupSegment

/-! # Memory after recovery and the next allocation frontier -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open CVP.Parameters (Schedule Fits)
open CVPRelease.Flow
open RecoverRows (Answer)
open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ} {ν : PMF (Exit (Answer a b c n))}

/-- A final frame for the entire call. Register 257 is protected. The low
raw ports are caller-saved across search. The setup-only frame is tighter. -/
def changes (p : Bank) (F : ℕ) := rg 0 257 ∪ rg 258 7 ∪ rg p.free (F-p.free)

structure Result (Z : Program) (p : Bank) (C : Twice.Cleared d n)
    (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n)
    (s : State) (y : Exit (Answer a b c n)) : Prop where
  pc : y.state.pc = s.pc + (program s.pc Z).length
  live : y.state.halted = false
  well : WellFormed y.state
  exhausted : y.state.mem 150 = 0
  data : Payload p C D R h y.state.mem
  header : RecoverRows.Header p.decoder n y.state.mem
  old : ∀ i, 265 ≤ i → i < p.free → y.state.mem i = s.mem i
  selected : Incumbent.TripleAt y.value.1 y.state.mem
  stored : ∀ i : Fin n, y.state.mem (p.free+i.val) = y.value.2 i ∧
    bits (y.state.mem (p.free+i.val)) ≤ coeffWidth D R h + 2
  value : y.value.2 = R.decode h y.value.1
  frontier : ∃ F : ℕ, y.state.mem 111 = (F : ℤ) ∧ p.free+n ≤ F ∧
    F ≤ Arena.maximum (p.search n) a b c (2^exponent n) d (rowWidth C R h) ∧
    Guest.Clean F y.state.mem ∧ SameOutside (changes p F) s.mem y.state.mem
  flag : (y.state.mem 141 = 0 ∧ y.value.1 = Incumbent.fallback (R.input C h)) ∨
    (y.state.mem 141 = 1 ∧ y.state.mem 145 = (R.input C h).cost y.value.1)

/-- The final frame includes the entire old heap, the gap at 257, and
the common clean tail. No claim is made that the arena was unused. -/
theorem final_frame {F : ℕ} (lo : p.free ≤ F) (old : Guest.Clean p.free m)
    (new : Guest.Clean F u) (gap : u 257 = m 257)
    (keep : ∀ i, 265 ≤ i → i < p.free → u i = m i) : SameOutside (changes p F) m u := by
  intro i hi
  simp only [changes, Finset.mem_union, mem_rg] at hi
  by_cases tail : F ≤ i
  · exact (new i tail).trans (old i (lo.trans tail)).symm
  by_cases one : i = 257
  · exact one ▸ gap
  exact keep _ (by omega) (by omega)

theorem Complete.result (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) : Result Z p C D R h s y := by
  obtain ⟨t, μ, setup, part, rfl⟩ := e.traced
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨x, out, _, val⟩ := part.valid z hz
  have keep (i : ℕ) (lo : 257 ≤ i) (hi : i < p.free) (ok : i = 257 ∨ 265 ≤ i) :
      z.state.mem i = s.mem i := by
    have free : i ∉ rg p.decoder.dst n := by
      rw [mem_rg, Bank.decoder]
      dsimp only
      omega
    exact (out.saved i lo (hi.trans_le (Nat.le_add_right ..)) free).trans
      (setup.path.frame i (by rw [mem_writes]; omega))
  have old (i : ℕ) (lo : 265 ≤ i) (hi : i < p.free) := keep i (by omega) hi (.inr lo)
  have gap := keep 257 le_rfl (lt_of_lt_of_le (by decide) setup.input.space.high) (.inl rfl)
  have dec := out.decoded.result
  obtain ⟨F, ptr, low, high, src⟩ := out.frontier
  have le : p.free ≤ F := (Nat.le_add_right ..).trans low
  have frame := final_frame le setup.input.clean src.clean gap old
  refine ⟨?_, out.decoded.physical.live, out.well, out.exhausted,
    setup.input.data.keep setup.input.space old, dec.data.data.header, old, ?_, ?_, ?_,
    ⟨F, ptr, low, high, src.clean, frame⟩, ?_⟩
  · change z.state.pc = _
    rw [out.pc, setup.physical.pc, program, List.length_append, length, Nat.add_assoc]
  · change Incumbent.TripleAt z.value.1 _
    rw [val]
    exact dec.selected
  · intro i
    refine ⟨?_, dec.width i⟩
    change z.state.mem _ = z.value.2 i
    rw [val]
    exact dec.stored i
  · change z.value.2 = R.decode h z.value.1
    rw [val]
    rfl
  · simp only [Exit.after, val, RecoverRows.answer]
    exact out.flag

theorem Result.read {y : Exit (Answer a b c n)} (r : Result Z p C D R h s y) :
    RecoverRows.read p.decoder n y.state.mem = y.value.2 :=
  funext fun i => (r.stored i).1

theorem Complete.charge (e : Complete H Z T plan K p C D R h s ν) :
    let v := rowWidth C R h
    let w := coeffWidth D R h
    let cap := bill plan K p n a b c d q v w s.pc Z
    totalTicks plan K p n a b c d v s.pc Z.length + 1 ≤ cap ∧
    totalTime plan K p n a b c d q v w s.pc Z + 1 ≤ cap := by
  obtain ⟨_, _, setup, _, _⟩ := e.traced
  exact setup.charge plan K Z

#print axioms final_frame
#print axioms Complete.result
#print axioms Complete.charge

end CVPRelease.RectSetup
