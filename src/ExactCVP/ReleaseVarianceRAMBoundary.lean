import ExactCVP.ReleaseVarianceRAMEmpty
import ExactCVP.ReleaseVarianceRAMPacked
import ExactCVP.ReleaseVarianceRAMSchedule

/-! # Cancellation, signed numerators, a late maximum and zero -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


/-- Unreduced inputs with common factors. The first two entries have unit
denominators, the third denominator sets the maximum, and the last is shorter. -/
def sample : Data 4 where
  D := 6
  d i := if i.val = 1 then 8 else if i.val = 2 then 5 else 1
  e i := if i.val = 0 then 15 else if i.val = 1 then 1 else if i.val = 2 then 3 else 5
  delta i := if i.val = 2 then 65 else 1
  Q := ⟨-5, 12, by decide, by decide⟩

theorem sample_values :
    sample.fieldBits = 7 ∧ sample.num 2 = -900 ∧ sample.den 2 = 152100 ∧
    qw (sample.q 0) = [-1, 1] ∧ qw (sample.q 1) = [-120, 1] ∧
    qw (sample.q 2) = [-1, 169] ∧ qw (sample.q 3) = [-3, 1] ∧
    sample.peak 0 = 0 ∧ sample.peak 1 = 1 ∧ sample.peak 2 = 7 ∧
    sample.peak 3 = 8 ∧ sample.peak 4 = 8 := by decide

theorem sample_meters :
    ticks 4 7 = 3318 ∧ width 4 7 2 = 135 ∧
    tapeBound 8 2 = 1123519418100 ∧ IntegerReverse.tapeBits 4 8 2 = 4494077672400 := by
  decide

variable {a : Bases} {m : Memory}

theorem sample_result (o : Output sample a 7 2 m) :
    WordsAt m a.qs [-1, 1, -120, 1, -1, 169, -3, 1] ∧
    m 212 = 8 ∧ m 254 = 1123519418100 ∧ m 213 = 4494077672400 := by
  obtain ⟨_, _, _, h0, h1, h2, h3, _, _, _, _, peak⟩ := sample_values
  obtain ⟨_, _, stride, total⟩ := sample_meters
  refine ⟨?_, ?_⟩
  · have a0 := o.pairs 0
    have a1 := o.pairs 1
    have a2 := o.pairs 2
    have a3 := o.pairs 3
    rw [h0] at a0
    rw [h1] at a1
    rw [h2] at a2
    rw [h3] at a3
    change WordsAt m a.qs ([-1,1] ++ ([-120,1] ++ ([-1,169] ++ [-3,1])))
    rw [ReverseRAM.array_append, ReverseRAM.array_append, ReverseRAM.array_append]
    exact ⟨a0, a1, a2, a3⟩
  · rw [o.prog.peak, o.stride, o.total, peak, stride, total]
    exact ⟨rfl, rfl, rfl⟩

/-- A simultaneous physical witness at any high base, including arbitrary
initial output and work words, with actual store clocks at any placement. -/
theorem sample_dirty {base : ℕ} (high : 256 < base) (dirty : Memory) :
    let a := packed base 4
    let W := window a 4 7 2
    ∃ m, Input sample a 2 m ∧ (∀ j, a.qs ≤ j → m j = dirty j) ∧
      m 212 = dirty 212 ∧ m 254 = dirty 254 ∧ m 256 = dirty 256 ∧
      ∀ s : State, s.mem = m → s.halted = false →
        ∃ z fuel, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) →
          Execution W (s.pc+110) P s z sample a 7 2 fuel ∧
          Schedule P (s.pc+48) s sample a 0 fuel ∧ fuel ≤ 3318 ∧
          WordsAt z.mem a.qs [-1, 1, -120, 1, -1, 169, -3, 1] ∧
          z.mem 212 = 8 ∧ z.mem 254 = 1123519418100 ∧ z.mem 213 = 4494077672400 := by
  intro a W
  obtain ⟨m, inp, _, old, work, stride, ctl⟩ := packed_input high sample 2 dirty
  refine ⟨m, inp, old, work 212 (by decide) (by decide), stride, ctl, ?_⟩
  rintro s rfl live
  have l := tight (packed_separate high 4) 7 2
  have fit := sample_values.1.le
  obtain ⟨z, fuel, all⟩ := placed (s := s) l inp fit live
  refine ⟨z, fuel, ?_⟩
  intro P code
  have e := all P code _ le_rfl
  exact ⟨e, e.schedule l fit live code, e.count.trans_eq sample_meters.1, sample_result e.result⟩

/-- The machine still measures 0/1 after a nontrivial raw denominator. -/
def zeroSample : Data 1 :=
  ⟨7, fun _ => 30, fun _ => 99, fun _ => 11, RationalChart.Exact.zero⟩

theorem zero_sample (sep : Separate a 1) (h : Input zeroSample a 0 m) :
    Runs (window a 1 7 0) text m (ticks 1 7) (writes a.qs 1) (fun u =>
      WordsAt u a.qs [0, 1] ∧ u 212 = 1 ∧ u 254 = (tapeBound 1 0 : ℤ)) := by
  have fits : zeroSample.fieldBits ≤ 7 := by decide
  have q : qw (zeroSample.q 0) = [0, 1] := by decide
  have mx : zeroSample.peak 1 = 1 := by decide
  apply (runs (tight sep 7 0) h fits).result
  intro v _ out
  have pair := out.pairs 0
  rw [q] at pair
  rw [out.prog.peak, out.stride, mx]
  exact ⟨pair, rfl, rfl⟩

#print axioms sample
#print axioms sample_values
#print axioms sample_meters
#print axioms sample_dirty
#print axioms zeroSample
#print axioms zero_sample

end CVPRelease.VarianceRAM
