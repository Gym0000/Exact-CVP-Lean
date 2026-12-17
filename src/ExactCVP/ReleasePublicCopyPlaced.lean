import ExactCVP.ReleasePublicCopyHalt

/-!
# Relocation, physical memory bounds and public output
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

variable {H : Program} {s t z : State} {p i L : ℕ} {bs : List Bool}

/-- Placement works in front of an arbitrary suffix, even another live program. -/
theorem placed_append (before after : Program) (make : ℕ → Program) :
    At (before ++ make before.length ++ after) before.length (make before.length) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The instruction clock, public output, exact memory equality and prefix
conditions refer to one execution from the given host state. -/
structure Placed (H : Program) (s t : State) (p : ℕ) (bs : List Bool) : Prop
    extends Halted H s t (ticks bs.length) (s.pc+57) (budget p s.pc bs.length)
      (writes bs.length) bs where
  layout : Layout (window p bs.length) p bs.length
  words : ∀ i ≤ bs.length, t.mem i = s.mem (p+i)
  canonical : ∀ i ≤ bs.length, t.mem i = loadBits bs i
  access : AtSteps H (ticks bs.length+1) s (Allowed (window p bs.length) p bs.length)
  span : ∀ B, s.pc+57 ≤ B → Span (window p bs.length) B H s t (ticks bs.length+1)

/-- Execute through the last load and fetch the halt at exactly pc+57. -/
theorem copy_placed (above : 257 < p) (sep : bs.length+1 ≤ p) (ptr : s.mem 204 = (p : ℤ))
    (src : Spec.Stores (OutStream.bufferView p s.mem) bs) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) : ∃ t, Placed H s t p bs := by
  have h : Layout (window p bs.length) p bs.length := ⟨above, sep, le_rfl⟩
  have slice := slice_of_stores src
  obtain ⟨v, path, words, out⟩ := copy_path h ptr slice
  obtain ⟨u, mem, pc, running, span⟩ := path.steps s rfl
  subst v
  unfold code at here
  have go := span H live here.left
  rw [copy_size] at go pc
  have first := go _ le_rfl
  have fetch : H[s.pc+57]? = some .halt := by
    have next := here.right
    rw [fragment_length, copy_size] at next
    exact next 0 (by decide)
  have stop : H[u.pc]? = some .halt := pc.symm ▸ fetch
  have before := path.writes H s rfl live here.left
  have targets := writePrefix_append first.run before
    (Build.Trace.first stop (by simp [writeTarget]))
  let t := u.advance 1 u.pc u.mem true
  have ended : Halted H s t (ticks bs.length) (s.pc+57) (budget p s.pc bs.length)
      (writes bs.length) bs := by
    refine ⟨⟨u, first.run, running live, pc, rfl⟩, fetch, targets, out, ?_⟩
    change u.time+1 ≤ _
    rw [budget, ← Nat.add_assoc]
    exact Nat.add_le_add_right first.time 1
  refine ⟨t, ended, h, fun i hi => (words i hi).trans (slice i hi).symm, words, ?_, ?_⟩
  · exact access_join first.run (path.access H s rfl live here.left)
      (access_one stop ⟨trivial, by simp [operands]⟩)
  · exact fun B hb => (go B hb).join (halt_span (running live) stop)

namespace Placed

theorem preserved (h : Placed H s t p bs) (hz : z ∈ (run H i s).support) :
    ∀ a ≥ p, z.mem a = s.mem a :=
  fun a ha => h.frame_at hz a (h.layout.outside ha)

theorem load_bound (h : Placed H s t p bs) (hz : z ∈ (run H i s).support)
    (live : z.halted = false) {d r : ℕ} (fetch : H[z.pc]? = some (.load d r)) :
    Register r ∧ p ≤ (z.mem r).toNat ∧ (z.mem r).toNat ≤ p+bs.length := by
  by_cases early : i < ticks bs.length+1
  · exact (h.access i early z hz live _ fetch).1
  · rw [h.later (by omega), PMF.mem_support_pure_iff] at hz
    subst z
    cases live.symm.trans h.stopped

/-- Addresses in the gap between the public words and the high source can
only be the saved-pointer input and the structured control word. -/
theorem addresses (h : Placed H s t p bs) (hz : z ∈ (run H i s).support)
    (live : z.halted = false) {op : Instr} (fetch : H[z.pc]? = some op) :
    (∀ a ∈ memoryAddresses z.mem op, a ∈ writes bs.length ∨ a = 204 ∨
      p ≤ a ∧ a ≤ p+bs.length) ∧
    ∀ x ∈ operands z.mem op, bits x ≤ addressBits (p+bs.length+1)+2 := by
  have early : i < ticks bs.length+1 := by
    by_contra late
    rw [h.later (by omega), PMF.mem_support_pure_iff] at hz
    subst z
    cases live.symm.trans h.stopped
  obtain ⟨rd, val⟩ := h.access i early z hz live _ fetch
  have wr := h.targets i early z hz live _ fetch
  constructor
  · cases op <;> simp [ReadOK, Register, memoryAddresses, writeTarget, mem_writes] at rd wr ⊢ <;>
      omega
  · simpa only [window, Window.env, Nat.max_zero, Nat.zero_add] using val

theorem bounds (h : Placed H s t p bs) (wf : WellFormed s) :
    t.time ≤ s.time + timeBound p s.pc bs.length ∧
    t.peak ≤ s.peak + 2*timeBound p s.pc bs.length := by
  have := budget_poly h.layout.above h.layout.separate s.pc
  have := h.time
  have := h.peak wf
  omega

end Placed

/-- A direct public contract with no initial clock normalization or suffix
condition. Peak accounting alone uses well-formedness. -/
theorem run_copy (above : 257 < p) (sep : bs.length+1 ≤ p) (ptr : s.mem 204 = (p : ℤ))
    (src : Spec.Stores (OutStream.bufferView p s.mem) bs) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) :
    ∃ t, run H (ticks bs.length+1) s = PMF.pure t ∧ t.halted = true ∧ t.pc = s.pc+57 ∧
      H[t.pc]? = some .halt ∧ Spec.Stores t.mem bs ∧ t.mem 0 = (bs.length : ℤ) ∧
      (∀ i ≤ bs.length, t.mem i = s.mem (p+i)) ∧ SameOutside (writes bs.length) s.mem t.mem ∧
      WritePrefix H s (ticks bs.length+1) (writes bs.length) ∧
      t.time ≤ s.time + timeBound p s.pc bs.length ∧
      (WellFormed s → t.peak ≤ s.peak + 2*timeBound p s.pc bs.length) ∧ Placed H s t p bs := by
  obtain ⟨t, h⟩ := copy_placed above sep ptr src live here
  exact ⟨t, h.run_eq, h.stopped, h.final_pc, h.final_pc.symm ▸ h.fetch, h.stores,
    (h.canonical 0 (Nat.zero_le _)).trans (loadBits_header _), h.words, h.frame, h.targets,
    h.time.trans (Nat.add_le_add_left (budget_poly above sep _) _), fun wf => (h.bounds wf).2, h⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.copy_placed
#print axioms CVPRelease.PublicCopy.Placed.addresses
#print axioms CVPRelease.PublicCopy.Placed.load_bound
#print axioms CVPRelease.PublicCopy.run_copy
