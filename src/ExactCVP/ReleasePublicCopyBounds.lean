import ExactCVP.ReleasePublicCopyTerminal

/-!
# Uniform writeback cost and both copies of the message
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

open LinftySVP.Algorithm (loadBits_header loadBits_bit)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPBase.Encoding (encode)

variable {H : Program} {s z : State} {w : Window} {p j pc n : ℕ}
  {t : Text} {bs : List Bool} {y : Reply n}

theorem Delivery.words (h : Delivery w H s z t p bs j) :
    ∀ i ≤ bs.length, z.mem i = loadBits bs i ∧ z.mem (p+i) = loadBits bs i := by
  obtain ⟨u, stage, done⟩ := h.handoff
  intro i hi
  exact ⟨done.canonical i hi, (done.preserved done.member _ (by omega)).trans (stage.result.read i hi)⟩

theorem Delivery.header (h : Delivery w H s z t p bs j) :
    z.mem 0 = (bs.length : ℤ) ∧ z.mem p = (bs.length : ℤ) := by
  simpa only [Nat.add_zero, loadBits_header] using h.words 0 (Nat.zero_le _)

theorem Delivery.tags (h : Delivery w H s z t p bs j) (i : Fin bs.length) :
    z.mem (1+i.val) = Pilot.B.tag (bs.get i) ∧ z.mem (p+1+i.val) = Pilot.B.tag (bs.get i) := by
  have eq := h.words (1+i.val) (by omega)
  rw [loadBits_bit, ← Nat.add_assoc] at eq
  exact eq

theorem Delivery.unused (h : Delivery w H s z t p bs j) {k : ℕ}
    {u : State} (hu : u ∈ (run H k s).support) (a : ℕ) (ha : p+bs.length+1 ≤ a) :
    u.mem a = s.mem a := by
  obtain ⟨v, _, done⟩ := h.handoff
  apply h.frame_at hu
  rw [totalWrites, Finset.mem_union, OutStream.mem_writes, OutStream.mem_scratch, mem_writes]
  have := done.layout.above
  omega

/-- The success status consumes one position. Every coefficient consumes
at least two more, so the exact field cost is linear in the emitted length. -/
theorem encodeTicks_linear (y : Reply n) :
    encodeTicks y ≤ 2 + 13*(Assembly.writeback y).length := by
  cases y with
  | none => change 8 ≤ 2 + 13*1; decide
  | some x =>
    have price := OutStream.cost_eq true (List.ofFn x)
    have len := OutStream.payload_length (List.ofFn x)
    rw [show (OutStream.lead true).length = 1 from rfl] at price
    change 1 + OutStream.cost true (List.ofFn x) ≤ 2 + 13*((encode (List.ofFn x)).length+1)
    omega

theorem writeDuration_linear (y : Reply n) :
    writeDuration y + 1 ≤ 22*(Assembly.writeback y).length + 42 := by
  have := encodeTicks_linear y
  have := ticks_linear (Assembly.writeback y).length
  unfold writeDuration copyDuration
  omega

theorem unit_mono {v : Window} {a b : ℕ} (cells : v.hi ≤ w.hi) (width : v.width ≤ w.width)
    (place : a ≤ b) : v.unit a ≤ w.unit b := by
  have bits_le : addressBits (max v.hi a) ≤ addressBits (max w.hi b) :=
    Nat.size_le_size (max_le_max cells place)
  simp only [Window.unit, Window.env, LinftySVP.Layered.price]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ bits_le) _)
    (Nat.pow_le_pow_left (by omega) _)

/-- A single conservative bound for both phases. The PC limit is the
address of the halt, independent of anything after it in the host. -/
def writebackBound (w : Window) (pc L : ℕ) : ℕ := w.unit (pc+119) * (22*L + 42)

theorem total_poly (fit : p+1+(Assembly.writeback y).length ≤ w.hi) (pc : ℕ) :
    totalBudget w pc choose (encodeTicks y) p (Assembly.writeback y).length ≤
      writebackBound w pc (Assembly.writeback y).length := by
  let L := (Assembly.writeback y).length
  have first : w.unit (pc+(lowered choose).size) ≤ w.unit (pc+119) :=
    unit_mono le_rfl le_rfl (by rw [choose_size]; omega)
  have last : (window p L).unit (pc+(lowered choose).size+57) ≤ w.unit (pc+119) :=
    unit_mono (by change p+L+1 ≤ w.hi; unfold L; omega) (Nat.zero_le _)
      (by rw [choose_size])
  have pos : 1 ≤ w.unit (pc+119) := by unfold Window.unit LinftySVP.Layered.price; omega
  calc
    _ ≤ w.unit (pc+119) * (writeDuration y + 1) := by
      unfold totalBudget budget writeDuration copyDuration
      rw [Nat.mul_add _ _ 1, Nat.mul_one, Nat.mul_add, Nat.add_assoc (w.unit (pc+119) * encodeTicks y)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ first)
        (Nat.add_le_add (Nat.mul_le_mul_right _ last) pos)
    _ ≤ _ := Nat.mul_le_mul_left _ (writeDuration_linear y)

theorem run_writeback (ready : Ready w s.mem p y) (live : s.halted = false)
    (here : At H s.pc (writebackCode s.pc)) :
    let bs := Assembly.writeback y
    let T := writebackBound w s.pc bs.length
    ∃ z, run H (writeDuration y+1) s = PMF.pure z ∧ z.halted = true ∧ z.pc = s.pc+119 ∧
      Spec.Stores z.mem bs ∧ Spec.Stores (OutStream.bufferView p z.mem) bs ∧
      WritePrefix H s (writeDuration y+1) (totalWrites p bs.length) ∧
      SameOutside (totalWrites p bs.length) s.mem z.mem ∧
      z.time ≤ s.time+T ∧ (WellFormed s → z.peak ≤ s.peak+2*T) ∧
      Delivery w H s z choose p bs (encodeTicks y) := by
  obtain ⟨z, h⟩ := writeback_placed ready live here
  have price := total_poly (y := y) (w := w) ready.fits s.pc
  refine ⟨z, h.run_eq, h.stopped, h.final_pc, h.stores, ?_, h.targets, h.frame,
    h.time.trans (Nat.add_le_add_left price _), fun wf => (h.peak wf).trans ?_, h⟩
  · exact stores_of_words (fun i hi => (h.words i hi).2)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.writeDuration_linear
#print axioms CVPRelease.PublicCopy.total_poly
#print axioms CVPRelease.PublicCopy.run_writeback
