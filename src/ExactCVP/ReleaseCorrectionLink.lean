import ExactCVP.ReleaseCorrectionText

/-! # Uniform execution of a structured transfer and the refill call -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run WellFormed space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main.Impl.Kit (Span)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (writePrefix_mono writePrefix_append)
open CVPBase.Distance.Rows (Layout)

variable {base N cap cp off j k m n up : ℕ} {P : Program} {s v z : State} {load : Bool}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {l : Layout}

/-- The same state is used for the Text semantics and for the public run. -/
structure Leg (P : Program) (s : State) (load : Bool) (base N cap cp off j : ℕ) (v : State) : Prop where
  span : Span (window cp cap) (s.pc+4) P s v j
  pc : v.pc = s.pc+4
  live : v.halted = false
  ticks : j ≤ 4
  value : v.mem (if load then 28 else base+N+off) = ↑cap
  frame : SameOutside (writes load (base+N+off)) s.mem v.mem
  localWrites : PrefixIn (transfer load off) s.mem j (writes load (base+N+off))
  prefixWrites : WritePrefix P s j (Finset.range cp)
  well : WellFormed v
  peak : v.peak ≤ max s.peak (space s.mem) + 2*(v.time-s.time)

/-- Only the input memory is needed to choose the duration and output.
The full state is chosen before all hosts, including randomized suffixes. -/
def Uniform (q : ℕ → Program) (u : Memory)
    (post : Program → State → ℕ → State → Prop) (k : ℕ) (out : Memory) : Prop :=
  ∀ s : State, s.mem = u → s.halted = false → ∃ z : State, z.mem = out ∧
    ∀ P, At P s.pc (q s.pc) → post P s k z

theorem transfer_addressable {u : Memory} (h : Ports base N cap off load u) (fit : base+N+off < cp) :
    ∃ j out, Uniform (fun _ => part load off) u
      (fun P s => Leg P s load base N cap cp off) j out := by
  obtain ⟨out, j, steps, len, value, fr, pre⟩ := transfer_runs h fit
  refine ⟨j, out, fun s mem live => ?_⟩
  subst u
  obtain ⟨v, data, pc, running, hosts⟩ := steps s rfl
  rw [transfer_size] at pc
  rw [← data] at value fr
  refine ⟨v, data, fun Q place => ?_⟩
  have first : Q[s.pc]? = some (.add 4 26 27) := place 0 (by simp [part])
  rw [part_eq load off s.pc] at place
  have span := hosts Q live place (s.pc+4) (by rw [transfer_size])
  have pos : 0 < j := by
    by_contra! hz
    have eq := span.run
    rw [show j = 0 by omega] at eq
    have same : s = v := pure_eq eq
    rw [same] at pc
    omega
  obtain ⟨well, peak⟩ := peak_of_first span.run pos live first (by simp) (by simp)
  refine ⟨span, pc, running live, len, value, fr, pre,
    writePrefix_mono (pre Q s rfl live place) ?_, well, peak⟩
  have low := h.low
  intro a ha
  simp [writes] at ha
  simp only [Finset.mem_range]
  split at ha <;> omega

theorem transfer_uniform (live : s.halted = false) (h : Ports base N cap off load s.mem)
    (fit : base+N+off < cp) :
    ∃ j v, ∀ P, At P s.pc (part load off) → Leg P s load base N cap cp off j v := by
  obtain ⟨j, _, all⟩ := transfer_addressable h fit
  obtain ⟨v, _, hosts⟩ := all s rfl live
  exact ⟨j, v, hosts⟩

theorem Leg.high (a : Leg P s load base N cap cp off j v) (n : ℕ) :
    WritePrefix P s j (Finset.range (cp+n)) :=
  writePrefix_mono a.prefixWrites (Finset.range_mono (Nat.le_add_right ..))

theorem Leg.kept (a : Leg P s load base N cap cp off j v)
    (i : ℕ) (h4 : i ≠ 4) (h5 : i ≠ 5)
    (hd : i ≠ if load then 28 else base+N+off) : v.mem i = s.mem i :=
  a.frame i (by simp only [writes, Finset.mem_insert, Finset.mem_singleton]; tauto)

theorem Leg.ready (a : Leg P s false base (count us) cap cp off j v)
    (h : Ready B t c us l base cp up s.mem) (lo : 8 ≤ off)
    (room : base+count us+off < l.coeff) : Ready B t c us l base cp up v.mem := by
  have low := h.low
  refine ⟨h.input.congr ?_ ?_ ?_, h.room⟩
  · intro i hi hi'
    exact a.kept i (by omega) (by omega) (by simp; omega)
  · intro i hi
    exact a.kept (base+count us+i) (by omega) (by omega) (by simp; omega)
  · intro i hi
    exact a.kept i (by omega) (by omega) (by simp; omega)

theorem Leg.ready_restore (a : Leg P s true base (count us) cap cp off j v)
    (h : Ready B t c us l base cp up s.mem) : Ready B t c us l base cp up v.mem := by
  have low := h.low
  have room := h.room
  refine ⟨h.input.congr ?_ ?_ ?_, room⟩
  · intro i hi hi'
    exact a.kept i (by omega) (by omega) (by simp; omega)
  · intro i hi
    exact a.kept (base+count us+i) (by omega) (by omega) (by simp; omega)
  · intro i hi
    exact a.kept i (by omega) (by omega) (by simp; omega)

theorem Ready.ports (h : Ready B t c us l base cp up s.mem) (reg : s.mem 28 = ↑cap) (off : ℕ) :
    Ports base (count us) cap off false s.mem :=
  ⟨h.low, h.input.source.header.table, h.input.source.header.length, reg⟩

theorem at_pad (e : ℕ) (q : Program) : At (List.replicate e .halt ++ q) e q := by
  simpa only [List.length_replicate, Nat.zero_add] using
    (At.self (List.replicate e (.halt : LinftySVP.Algorithm.Instr) ++ q)).right

/-- No assumption about the old loop-cap word. This version fits the
original compact layout. Register 28 is a source and may be clobbered. -/
theorem once_uniform (live : s.halted = false) (h : Ready B t c us l base cp up s.mem)
    (reg : s.mem 28 = ↑cap) :
    ∃ j v k z, ∀ P, At P s.pc (once s.pc) →
      Leg P s false base (count us) cap cp 8 j v ∧
      Returned P v B t c us l base cp up cap k z := by
  have room := h.room
  have high := h.high
  obtain ⟨j, v, legs⟩ := transfer_uniform live (h.ports reg 8) (cp := cp) (by omega)
  have a := legs _ (at_pad _ _)
  obtain ⟨k, z, runs⟩ := uniform (cap := cap) a.live (a.ready h le_rfl (by omega)) a.value
  refine ⟨j, v, k, z, fun Q pos => ⟨legs Q pos.left, runs Q ?_⟩⟩
  rw [a.pc]
  exact pos.right

theorem once_run (place : At P s.pc (once s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (reg : s.mem 28 = ↑cap) :
    ∃ j v k z, Leg P s false base (count us) cap cp 8 j v ∧
      Returned P v B t c us l base cp up cap k z ∧ run P (j+k) s = PMF.pure z ∧
      z.pc = s.pc+124 ∧ WritePrefix P s (j+k) (Finset.range (cp+n)) := by
  obtain ⟨j, v, k, z, hosts⟩ := once_uniform live h reg
  obtain ⟨a, b⟩ := hosts P place
  exact ⟨j, v, k, z, a, b, (Input.continue_run a.span.run k).trans b.law,
    by rw [b.pc, a.pc], writePrefix_append a.span.run (a.high n) b.writes⟩

end CVPRelease.Correction

#print axioms CVPRelease.Correction.transfer_uniform
#print axioms CVPRelease.Correction.once_run
