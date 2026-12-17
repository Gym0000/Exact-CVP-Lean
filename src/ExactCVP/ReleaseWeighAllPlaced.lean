import ExactCVP.ReleaseWeighAllTrace

/-!
# Charged placement of both programs

One return state and count work for every enclosing image at the given PC.
The witnesses for data, frames, prefix bounds, elapsed time and peak coincide.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- A charged call at a live PC. The enclosing program and upper bound on
jump targets are chosen after the state and instruction count. -/
structure Charged (W : Window) (t : Text) (s : State) (budget : ℕ) (E : Finset ℕ)
    (post keep : Memory → Prop) (z : State) (n : ℕ) : Prop where
  count : n ≤ budget
  steps : Steps W t s.mem z.mem n
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  result : post z.mem
  frame : SameOutside E s.mem z.mem
  written : PrefixIn t s.mem n E
  placed : ∀ P, At P s.pc (fragment ctl (lowered t) s.pc) →
    run P n s = PMF.pure z ∧ WritePrefix P s n E ∧
    (∀ i ≤ n, ∀ v ∈ (run P i s).support, SameOutside E s.mem v.mem ∧ keep v.mem) ∧
    (∃ q op, GaussRAM.PriceTrace P s z n q op ∧
      z.time = s.time + ∑ i ∈ Finset.range n, instructionCost (q i).mem (op i)) ∧
    z.peak ≤ max s.peak (space s.mem + 2 * (z.time - s.time)) ∧
    ∀ L, s.pc + (lowered t).size ≤ L →
      Span W L P s z n ∧ z.time ≤ s.time + W.unit L * budget ∧
      z.peak ≤ max s.peak (space s.mem + 2 * (W.unit L * budget))

variable {W : Window} {s z : State} {m u : Memory} {N a d c b w t : ℕ}
    {v : Fin N → Fraction} {Q : Fraction}

theorem charged {prog : Text} {budget : ℕ} {E : Finset ℕ} {post keep : Memory → Prop}
    (clean : coinFree (lowered prog) = true) (live : s.halted = false)
    (cert : Runs W prog s.mem budget E post)
    (protect : ∀ m, SameOutside E s.mem m → keep m) :
    ∃ z n, Charged W prog s budget E post keep z n := by
  obtain ⟨m, n, path, bound, out, fr, pre⟩ := cert
  obtain ⟨z, mem, pc, running, all⟩ := path s rfl
  refine ⟨z, n, bound, mem.symm ▸ path, pc, running live, mem.symm ▸ out, mem.symm ▸ fr, pre, ?_⟩
  intro P code
  have span := all P live code _ le_rfl
  have wr := pre P s rfl live code
  obtain ⟨q, op, tr⟩ := trace_of_steps clean path live code span.run
  have peak := trace_peak tr
  refine ⟨span.run, wr, ?_, ⟨q, op, tr, tr.time⟩, peak, ?_⟩
  · intro i hi y hy
    have f := wr.frame i hi y hy
    exact ⟨f, protect _ f⟩
  · intro L limit
    have here := all P live code L limit
    have time := here.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
    exact ⟨here, time, peak.trans (by omega)⟩

/-- Explicit read-only guarantee outside the one or two output ranges.
This also covers high addresses beyond the caller's window. -/
def HighFrame (m : Memory) (outputs : Finset ℕ) (u : Memory) : Prop :=
  ∀ k, 257 ≤ k → k ∉ outputs → u k = m k

theorem high_frame (f : SameOutside (writes d N) m u) :
    HighFrame m (rg d N) u := by
  intro k high out
  apply f
  rw [mem_writes]
  rw [mem_rg] at out
  omega

theorem full_high_frame (f : SameOutside (fullWrites d c N) m u) :
    HighFrame m (rg d N ∪ rg c N) u := by
  intro k high out
  apply f
  simp only [fullWrites, Finset.mem_union, mem_writes, mem_rg]
  simp only [Finset.mem_union, mem_rg] at out
  omega

theorem full_frame (layout : FullLayout W a d c N) (input : Inputs m a d b v Q)
    (addr : m 223 = (c : ℤ)) (f : SameOutside (fullWrites d c N) m u) :
    Inputs u a d b v Q ∧ u 223 = (c : ℤ) := by
  have dst := layout.dst
  have cum := layout.cumulative
  have src := layout.high
  have sep := layout.separated
  have sep' := layout.srcApart
  unfold apart at sep sep'
  have same (k : ℕ) (ok : k = 210 ∨ 217 ≤ k ∧ k ≤ 223) : u k = m k := by
    apply f
    simp only [fullWrites, Finset.mem_union, mem_writes, mem_rg]
    omega
  have array (k : ℕ) (lo : a ≤ k) (hi : k < a+2*N) : u k = m k := by
    apply full_high_frame f k (by omega)
    simp only [Finset.mem_union, mem_rg]
    omega
  exact ⟨⟨⟨(same _ (by decide)).trans input.base, (same _ (by decide)).trans input.count,
    fun i => (array _ (by omega) (by omega)).trans (input.num i),
    fun i => (array _ (by omega) (by omega)).trans (input.den i)⟩,
    ⟨(same _ (by decide)).trans input.precision, (same _ (by decide)).trans input.scaleNum,
      (same _ (by decide)).trans input.scaleDen, (same _ (by decide)).trans input.destination⟩⟩,
    (same _ (by decide)).trans addr⟩

theorem execution (layout : Layout W a d N) (wide : width w t b ≤ (W.env 0).width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs s.mem a d b v Q)
    (live : s.halted = false) :
    ∃ z n, Charged W text s (ticks N b) (writes d N) (Result a d b v hN Q)
      (fun m => Inputs m a d b v Q ∧ HighFrame s.mem (rg d N) m) z n :=
  charged text_clean live (runs layout wide hN hQ hv ht hb input)
    (fun _ f => ⟨input.frame layout f, high_frame f⟩)

theorem full_execution (layout : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs s.mem a d b v Q)
    (addr : s.mem 223 = (c : ℤ)) (live : s.halted = false) :
    ∃ z n, Charged W fullText s (fullTicks N b) (fullWrites d c N) (FullResult a d c b v hN Q)
      (fun m => (Inputs m a d b v Q ∧ m 223 = (c : ℤ)) ∧
        HighFrame s.mem (rg d N ∪ rg c N) m) z n :=
  charged full_clean live (full_runs layout wide hN hQ hv ht hb input addr)
    (fun _ f => ⟨full_frame layout input addr f, full_high_frame f⟩)

#print axioms charged
#print axioms execution
#print axioms full_execution

end CVPRelease.WeighAll
