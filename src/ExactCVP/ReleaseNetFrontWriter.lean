import ExactCVP.ReleaseNetFrontCost

/-! # Handoff from an existing physical tape writer

This is an optional composition theorem. The deterministic text starts at
the writer's actual exit PC and reads its resident tags in place. The exit
law remembers each tape's own elapsed transition count.
-/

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
variable {d : ℕ}

/-- The writer touches neither the rank, height nor base in the caller's
bank. Its old counters and scratch words need no restoration. -/
theorem after_writer (writer : TapeRAM.TapeRun w P s p (NetTape.length n H)) (high : 257 < p)
    (rank : s.mem 210 = (n : ℤ)) (height : s.mem 211 = (H : ℤ)) (base : s.mem 212 = (p : ℤ))
    (code : At P (s.pc+15) (ramFragment ctl (lowered frontText) (s.pc+15))) (x : Tape n H) :
    ∃ z, Execution (window p n H) P (TapeRAM.tapeOut s x) z p x := by
  have keep := writer.call.frame (TapeRAM.tapeLaw_mem x)
  have outside (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 212) :
      a ∉ TapeRAM.tapeWrites p (NetTape.length n H) := by
    simp only [TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  have e : Entry (TapeRAM.tapeOut s x).mem p x :=
    ⟨(keep 210 (outside _ le_rfl (by decide))).trans rank,
     (keep 211 (outside _ (by decide) (by decide))).trans height,
     (keep 212 (outside _ (by decide) le_rfl)).trans base, writer.resident x⟩
  apply front_placed (window_bounds (high_away (by omega))) e (writer.call.live x)
  rw [writer.call.pc x]
  exact code

/-- Real exit states and their joint law. Applying the pure client to those
states agrees exactly with preparing a uniform flat tape, including padding. -/
theorem writer_client (A : Spec.Basis d n)
    (writer : TapeRAM.TapeRun w P s p (NetTape.length n H)) (high : 257 < p)
    (rank : s.mem 210 = (n : ℤ)) (height : s.mem 211 = (H : ℤ)) (base : s.mem 212 = (p : ℤ))
    (code : At P (s.pc+15) (ramFragment ctl (lowered frontText) (s.pc+15))) :
    ∃ ret : Tape n H → RAMState,
      (∀ x, Execution (window p n H) P (TapeRAM.tapeOut s x) (ret x) p x) ∧
      Flow.Segment P s (TapeRAM.tapeTicks (NetTape.length n H) + budget H)
        ((TapeRAM.tapeLaw (NetTape.length n H)).map fun x =>
          Flow.Exit.mk x (ret x) (TapeRAM.tapeTicks (NetTape.length n H) + ticks x)) ∧
      ((TapeRAM.tapeLaw (NetTape.length n H)).map fun x => continuation A H (ret x).mem) =
        (Draw.uniform (Tape n H)).map (NetTape.prepare A H) := by
  choose ret exec using after_writer writer high rank height base code
  refine ⟨ret, exec, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact Nat.add_le_add_left (ticks_le x) _
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    change ret x ∈ (ramRun P (TapeRAM.tapeTicks (NetTape.length n H) + ticks x) s).support
    rw [writer.call.resume]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨x, hx, by rw [(exec x).toPlaced.returned]; simp⟩
  · intro N hN
    let k := TapeRAM.tapeTicks (NetTape.length n H)
    have hk : k ≤ N := (Nat.le_add_right ..).trans hN
    conv_lhs => rw [← Nat.add_sub_of_le hk, writer.call.resume]
    rw [PMF.bind_map]
    apply Flow.bind_on
    intro x _
    change ramRun P (N-k) (TapeRAM.tapeOut s x) = ramRun P (N-(k+ticks x)) (ret x)
    have h := ticks_le x
    have hn : k + budget H ≤ N := hN
    rw [← (exec x).resume, show ticks x + (N - (k+ticks x)) = N-k by omega]
  · have eq : (fun x => continuation A H (ret x).mem) = NetTape.prepare A H :=
      funext fun x => (exec x).result.prepare A
    rw [eq, TapeRAM.tapeLaw_fair, Draw.fairBits_uniform]

#print axioms after_writer
#print axioms writer_client
end CVPRelease.NetFront
