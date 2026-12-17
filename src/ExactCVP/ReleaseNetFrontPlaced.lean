import ExactCVP.ReleaseNetFrontClient

/-! # Exact access order and return in an arbitrary caller -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {p n H : ℕ} {x : Tape n H}
  {P : RAMProgram} {s z y : RAMState}

theorem bin_addresses (p : ℕ) (x : Tape n H) :
    (binReads p x).map Prod.fst = List.range' p (2 * binBits H) := by
  rw [binReads, List.map_append, PickTicket.tagReads_addresses, PickTicket.tagReads_addresses,
    List.length_ofFn, List.length_ofFn, two_mul, ← List.range'_append, one_mul]

theorem active_addresses (p : ℕ) (x : Tape n H) :
    (activeReads p x).map Prod.fst = List.range' (modPtr p H) (u x + 16) ++
      List.range' (signPtr p n H) (v x + 1) := by
  rw [activeReads, List.map_append, List.map_cons, PickTicket.tagReads_addresses,
    PickTicket.tagReads_addresses, List.length_ofFn, List.length_ofFn]
  rfl

/-- Physical load addresses in order, with no positions for the skipped
offset suffix, the entire residue, or the unused magnitude suffix. -/
theorem reads_addresses (p : ℕ) (x : Tape n H) :
    (reads p x).map Prod.fst = List.range' p (2 * binBits H) ++
      if u x ≤ H ∧ v x ≤ H then
        List.range' (modPtr p H) (u x + 16) ++ List.range' (signPtr p n H) (v x + 1)
      else [] := by
  rw [reads, List.map_append, bin_addresses]
  split
  · rw [active_addresses]
  · rfl

theorem loads_le (p : ℕ) (x : Tape n H) : (reads p x).length ≤ 2 * binBits H + 2 * H + 17 := by
  rw [← List.length_map (f := Prod.fst), reads_addresses]
  split <;> simp only [List.length_append, List.length_range', List.length_nil] <;> omega

theorem residue_unread (p : ℕ) (x : Tape n H) {i : ℕ} (hi : i < Residue.budget n H 1) :
    resPtr p H + i ∉ (reads p x).map Prod.fst := by
  rw [reads_addresses]
  split
  · simp only [List.mem_append, List.mem_range'_1, signPtr, resPtr, modPtr]
    omega
  · simp only [List.append_nil, List.mem_range'_1, resPtr, modPtr]
    omega

private theorem tag_small (b : Bool) : ramBits (Pilot.B.tag b) ≤ 2 := by cases b <;> decide

private theorem tags_small {a : ℕ} {t : ℤ} {ys : List Bool}
    (h : (a,t) ∈ PickTicket.tagReads p ys) : ramBits t ≤ 2 := by
  induction ys generalizing p with
  | nil => cases h
  | cons b ys ih =>
    rw [PickTicket.tagReads, List.mem_cons] at h
    rcases h with h | h
    · rw [show t = Pilot.B.tag b from congrArg Prod.snd h]
      exact tag_small b
    · exact ih h

theorem reads_small {a : ℕ} {t : ℤ} (h : (a,t) ∈ reads p x) : ramBits t ≤ 2 := by
  rw [reads, binReads, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact tags_small h
  · exact tags_small h
  · split at h
    · rw [activeReads, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact tags_small h
      · rw [show t = Pilot.B.tag (sign x) from congrArg Prod.snd h]
        exact tag_small _
      · exact tags_small h
    · cases h

/-- One and the same state witnesses the full return, its placement,
the access log and every admissible price envelope. -/
structure Execution (w : Window) (P : RAMProgram) (s z : RAMState) (p : ℕ)
    (x : Tape n H) : Prop extends
    Lookup.Placed w P s z frontText (ticks x) (budget H) writes (Result p x) (reads p x) where
  bounds : Bounds w p n H
  entry : Entry s.mem p x

theorem front_placed (b : Bounds w p n H) (e : Entry s.mem p x) (live : s.halted = false)
    (code : At P s.pc (ramFragment ctl (lowered frontText) s.pc)) :
    ∃ z, Execution w P s z p x := by
  obtain ⟨_, f, out⟩ := front_path b e
  obtain ⟨z, placed⟩ := Lookup.Placed.of_path (post := Result p x) f (ticks_le x) out live code
  exact ⟨z, placed, b, e⟩

namespace Execution

variable (g : Execution w P s z p x)
include g

theorem resume (extra : ℕ) : ramRun P (ticks x + extra) s = ramRun P extra z := by
  rw [LinftySVP.Algorithm.run_add, g.toPlaced.returned, PMF.pure_bind]

theorem resident {j : ℕ} (hj : j ≤ ticks x) (hy : y ∈ (ramRun P j s).support) :
    Entry y.mem p x ∧ SameOutside writes s.mem y.mem :=
  ⟨g.entry.frame g.bounds (g.toPlaced.during hj hy), g.toPlaced.during hj hy⟩

theorem no_tape_write {j : ℕ} (hj : j < ticks x) (hy : y ∈ (ramRun P j s).support)
    (live : y.halted = false) {op : RAMInstr} (fetch : P[y.pc]? = some op)
    (i : Fin (NetTape.length n H)) : writeTarget y.mem op ≠ some (p+i.val) :=
  fun eq => g.bounds.away _ i.isLt (g.toPlaced.trace.writes j hj y hy live op fetch _ eq)

theorem loads (a : ℕ) (t : ℤ) :
    Ticket.Loaded P s (ticks x) a t ↔ (a,t) ∈ reads p x := g.toPlaced.trace.loaded_iff a t

theorem no_residue_load (i : Fin (Residue.budget n H 1)) (t : ℤ) :
    ¬Ticket.Loaded P s (ticks x) (resPtr p H + i.val) t := by
  rw [g.loads]
  exact fun h => residue_unread p x i.isLt (List.mem_map_of_mem (f := Prod.fst) h)

theorem padding_reads (flag : z.mem 220 = 0) :
    Ticket.Executed P writes s (ticks x) (binReads p x) := by
  have invalid := g.result.padding_iff.mp flag
  have trace := g.toPlaced.trace
  rw [reads, ite_eq_right (show ¬(u x ≤ H ∧ v x ≤ H) by omega), List.append_nil] at trace
  exact trace

end Execution

#print axioms reads
#print axioms reads_addresses
#print axioms front_placed
#print axioms Execution.resume
#print axioms Execution.no_tape_write
#print axioms Execution.no_residue_load
end CVPRelease.NetFront
