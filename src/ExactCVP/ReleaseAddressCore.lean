import ExactCVP.ReleaseGuest
import RSA.RAM.Lib.Compose.Trace

/-!
# Exact intervals for raw relocation code

A placement specifies actual opcodes in the surrounding program. We use
the machine's write-prefix relation directly, since the branch targets
of these instruction lists are absolute. The initial clock and peak are
arbitrary. Only the optional peak estimate needs a well-formed state.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open CVPRelease.Guest

variable {P A B : Program} {pc next stop k l c d F n : ℕ}
  {m u v g : Memory} {E D : Finset ℕ} {xs : List ℕ}

theorem placed_left (h : Placed P pc (A ++ B)) : Placed P pc A := by
  intro i hi
  rw [h i (by simp only [List.length_append]; omega), List.getElem?_append_left hi]

theorem placed_right (h : Placed P pc (A ++ B)) : Placed P (pc + A.length) B := by
  intro i hi
  rw [Nat.add_assoc, h _ (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem placed_append (ha : Placed P pc A) (hb : Placed P (pc + A.length) B) :
    Placed P pc (A ++ B) := by
  intro i hi
  by_cases h : i < A.length
  · rw [List.getElem?_append_left h, ha i h]
  · simp only [List.length_append] at hi
    rw [List.getElem?_append_right (by omega), ← hb _ (by omega)]
    congr 1
    omega

/-- Result of a placed interval, with exact fuel, exact charged time and
a write footprint valid at every prefix, including both sides of a branch. -/
structure Returns (P : Program) (pc : ℕ) (m : Memory) (stop : ℕ) (u : Memory)
    (fuel charge : ℕ) (writes : Finset ℕ) : Prop where
  bank : ∀ a ∈ writes, 223 ≤ a ∧ a ≤ 227
  exec : ∀ s : State, s.pc = pc → s.mem = m → s.halted = false →
    ∃ t : State, run P fuel s = PMF.pure t ∧ t.pc = stop ∧ t.halted = false ∧
      t.mem = u ∧ t.time = s.time + charge ∧ WritePrefix P s fuel writes

namespace Returns

theorem seq (h : Returns P pc m next u k c E) (j : Returns P next u stop v l d D) :
    Returns P pc m stop v (k + l) (c + d) (E ∪ D) where
  bank a ha := (Finset.mem_union.mp ha).elim (h.bank a) (j.bank a)
  exec s hp hm live := by
    obtain ⟨t, ht, pt, lt, mt, ct, wt⟩ := h.exec s hp hm live
    obtain ⟨z, hz, pz, lz, mz, cz, wz⟩ := j.exec t pt mt lt
    refine ⟨z, ?_, pz, lz, mz, ?_, ?_⟩
    · rw [run_add, ht, PMF.pure_bind, hz]
    · rw [cz, ct, Nat.add_assoc]
    · exact RSA.RAM.Lib.Compose.writePrefix_append ht
        (RSA.RAM.Lib.Compose.writePrefix_mono wt Finset.subset_union_left)
        (RSA.RAM.Lib.Compose.writePrefix_mono wz Finset.subset_union_right)

theorem seq_same (h : Returns P pc m next u k c E) (j : Returns P next u stop v l d E) :
    Returns P pc m stop v (k + l) (c + d) E := by
  simpa only [Finset.union_self] using h.seq j

/-- No intermediate observer can see a write outside the declared footprint. -/
theorem prefix_frame (h : Returns P pc m stop u k c E) {s t : State}
    (hp : s.pc = pc) (hm : s.mem = m) (live : s.halted = false) (hl : l ≤ k)
    (ht : t ∈ (run P l s).support) : SameOutside E m t.mem := by
  obtain ⟨_, _, _, _, _, _, w⟩ := h.exec s hp hm live
  rw [← hm]
  exact w.frame l hl t ht

theorem outside (h : Returns P pc m stop u k c E) : SameOutside E m u := by
  let s : State := { pc := pc, mem := m, halted := false, time := 0, peak := 0 }
  obtain ⟨t, path, _, _, mt, _, w⟩ := h.exec s rfl rfl rfl
  rw [← mt]
  exact w.frame k le_rfl t (by rw [path]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)

theorem unchanged (h : Returns P pc m stop u k c E) (a : ℕ) (ha : a < 223 ∨ 227 < a) :
    u a = m a := h.outside a (fun hit => by have := h.bank a hit; omega)

theorem frame (h : Returns P pc m stop u k c E) (F : ℕ) : Frame F m u :=
  fun a _ ha => h.unchanged a (by omega)

theorem regs (h : Returns P pc m stop u k c E) (hr : Regs F n m) : Regs F n u := by
  unfold Regs
  rw [h.unchanged 220 (by decide), h.unchanged 221 (by decide), h.unchanged 222 (by decide)]
  exact hr

theorem image (h : Returns P pc m stop u k c E) (hf : 257 ≤ F)
    (im : Image F g xs m) : Image F g xs u where
  values a := (h.unchanged _ (by unfold data; omega)).trans (im.values a)
  journal j := (h.unchanged _ (by unfold slot; omega)).trans (im.journal j)
  covered := im.covered

theorem peak (h : Returns P pc m stop u k c E) {s t : State}
    (hp : s.pc = pc) (hm : s.mem = m) (live : s.halted = false) (well : WellFormed s)
    (ht : t ∈ (run P k s).support) : t.peak ≤ s.peak + 2 * c := by
  obtain ⟨z, path, _, _, _, clock, _⟩ := h.exec s hp hm live
  have bound := peak_le_initial_plus_twice_elapsed P k s t well ht
  rw [path, PMF.mem_support_pure_iff] at ht
  rw [← ht] at clock
  rw [clock, Nat.add_sub_cancel_left] at bound
  exact bound

/-- One actual deterministic instruction. The footprint is checked against
the fetched instruction and the incoming machine memory. -/
theorem one {i : Instr} (fetch : P[pc]? = some i) (halt : i ≠ .halt)
    (coin : ∀ a, i ≠ .randBit a) (bank : ∀ a ∈ E, 223 ≤ a ∧ a ≤ 227)
    (write : ∀ a, writeTarget m i = some a → a ∈ E) :
    Returns P pc m (i.exec pc m).1 (i.exec pc m).2 1 (instructionCost m i) E where
  bank := bank
  exec s hp hm live := by
    have lookup : P[s.pc]? = some i := hp.symm ▸ fetch
    refine ⟨deterministicState s i, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · rw [run_one, step_deterministic P s i live lookup halt coin]
    · simp only [deterministicState, FasterSVP.RAM.State.advance, hp, hm]
    · simp only [deterministicState, FasterSVP.RAM.State.advance, hp, hm]
    · simp only [deterministicState, FasterSVP.RAM.State.advance, hm]
    · intro j hj t ht _ op found a hit
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      obtain rfl : t = s := (PMF.mem_support_pure_iff _ _).mp ht
      obtain rfl : op = i := Option.some.inj (found.symm.trans lookup)
      rw [hm] at hit
      exact write a hit

end Returns

end CVPRelease.Address
