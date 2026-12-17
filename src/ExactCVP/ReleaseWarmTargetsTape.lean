import ExactCVP.ReleaseWarmTargetsTemporary

/-!
# A physical join to the fair tape

The descriptor addresses used by the sampler are deliberately left alone
by the deterministic loop. The duration of each continuation can depend on
the selected columns through the two gcd computations.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

open TapeRAM

def sampled : Text := .seq tapeText targets

theorem sampled_size : (lowered sampled).size = 126 := rfl

def sampledWrites (d : Bases) (m n : ℕ) := tapeWrites d.tape n ∪ writes d.left d.right m

def sampledTime (d : Bases) (m n b hi L : ℕ) :=
  tapeCost n (addrWidth d.tape n L) + time m n b (addrBits (max hi L))

/-- The tape can start dirty. Its writes must preserve the rational input. -/
def TapeApart (d : Bases) (m n : ℕ) :=
  Disjoint (rg d.matrix (2*n*m) ∪ rg d.target (2*m)) (rg d.tape n)

variable {W : Window} {P : Host} {s : Cpu} {m n b : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ}

/-- The first breakpoint is the actual entry to the deterministic text. -/
theorem handoff (place : Layout W d m n) (apart : TapeApart d m n)
    (regs : Regs s.mem d n m) (mat : MatrixAt s.mem d.matrix B) (tgt : ArrayAt s.mem d.target t)
    (w : Tape n) (ready : Prepared (tapeOut s w).mem d.tape n)
    (res : Resident (tapeOut s w).mem d.tape w)
    (fr : SameOutside (tapeWrites d.tape n) s.mem (tapeOut s w).mem) :
    Regs (tapeOut s w).mem d n m ∧ Inputs (tapeOut s w).mem d B t w := by
  have low := place.tape.low
  have keep (i : ℕ) (lo : 202 ≤ i) (hi : i ≤ 207) (ne : i ≠ 206) :
      (tapeOut s w).mem i = s.mem i := by
    apply fr
    simp only [tapeWrites, descriptors, writerRegs, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_rg]
    omega
  have fields (i : ℕ) (hi : i ∈ rg d.matrix (2*n*m) ∪ rg d.target (2*m)) :
      (tapeOut s w).mem i = s.mem i := by
    have off := Finset.disjoint_left.mp apart hi
    have := place.matrix.low
    have := place.target.low
    apply fr
    simp only [tapeWrites, descriptors, writerRegs, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_rg] at hi off ⊢
    omega
  exact ⟨⟨ready.toArgs, (keep _ le_rfl (by decide) (by decide)).trans regs.matrix,
    (keep _ (by decide) (by decide) (by decide)).trans regs.target,
    (keep _ (by decide) (by decide) (by decide)).trans regs.left,
    (keep _ (by decide) (by decide) (by decide)).trans regs.right,
    (keep _ (by decide) le_rfl (by decide)).trans regs.count⟩,
    mat.keep (fun i lo hi => fields i (Finset.mem_union_left _ (mem_rg.mpr ⟨lo, hi⟩))),
    tgt.keep (fun i lo hi => fields i (Finset.mem_union_right _ (mem_rg.mpr ⟨lo, hi⟩))), res⟩

/-- Combine the actual tape law with per-sample fuel witnesses. There is no
uniformization by running the host past the end of a short computation. -/
theorem variable_segment {α : Type} {μ : PMF α} {f z : α → Cpu} {j : α → ℕ} {k M : ℕ}
    (start : executeFor P k s = μ.map f)
    (stop : ∀ a, executeFor P (j a) (f a) = PMF.pure (z a)) (le : ∀ a, j a ≤ M) :
    Flow.Segment P s (k+M) (μ.map fun a => Flow.Exit.mk a (z a) (k+j a)) := by
  constructor
  · intro x hx
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact Nat.add_le_add_left (le a) k
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    change z a ∈ (executeFor P (k+j a) s).support
    rw [LinftySVP.Algorithm.run_add, start]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨f a,
      (PMF.mem_support_map_iff ..).mpr ⟨a, ha, rfl⟩, by rw [stop]; simp⟩
  · intro fuel enough
    conv_lhs => rw [← Nat.add_sub_of_le (show k ≤ fuel by omega),
      LinftySVP.Algorithm.run_add, start, PMF.bind_map]
    rw [PMF.bind_map]
    apply Flow.bind_on
    intro a _
    have := le a
    change executeFor P (fuel-k) (f a) = executeFor P (fuel-(k+j a)) (z a)
    conv_lhs => rw [← Nat.add_sub_of_le (show j a ≤ fuel-k by omega),
      LinftySVP.Algorithm.run_add, stop, PMF.pure_bind]
    rw [Nat.sub_sub]

/-- A distribution of physical live exits. The sampler runs once, with
probability law exactly `Draw.fairBits n`, including at n = 0. -/
theorem full_tape_targets (place : Layout W d m n) (apart : TapeApart d m n)
    (fields : Widths b B t) (regs : Regs s.mem d n m)
    (mat : MatrixAt s.mem d.matrix B) (tgt : ArrayAt s.mem d.target t)
    (live : s.halted = false) (here : At P s.pc (image sampled s.pc)) :
    ∃ (z : Tape n → Cpu) (j : Tape n → ℕ),
      Flow.Segment P s (tapeTicks n + ticks m n b)
        ((Draw.fairBits n).map fun w => Flow.Exit.mk w (z w) (tapeTicks n + j w)) ∧
      PrefixSafe P s (tapeTicks n) (tapeCost n (addrWidth d.tape n P.length)) (tapeWrites d.tape n) ∧
      ∀ w, Placed W.hi b d B t w P (tapeOut s w) (z w) (j w) ∧
        WriteWidths P (tapeOut s w) (j w) (tempBits n b (addrBits (max W.hi P.length))) ∧
        (z w).pc = s.pc + 126 ∧ Prepared (z w).mem d.tape n ∧
        SameOutside (sampledWrites d m n) s.mem (z w).mem ∧
        (z w).time ≤ s.time + sampledTime d m n b W.hi P.length ∧
        (z w).peak ≤ baseline s + 2 * sampledTime d m n b W.hi P.length := by
  obtain ⟨call, _, safe, _, data, _⟩ :=
    TapeRAM.full_tape place.tape.low regs.toArgs live (P := P) here.first
  have cases (w : Tape n) : ∃ z j, Placed W.hi b d B t w P (tapeOut s w) z j ∧
      WriteWidths P (tapeOut s w) j (tempBits n b (addrBits (max W.hi P.length))) := by
    obtain ⟨pc, alive, ready, res, fr⟩ := data w
    obtain ⟨args, src⟩ := handoff place apart regs mat tgt w ready res fr
    apply targets_sized place fields args src alive
    rw [pc]
    exact here.second
  choose z j run using cases
  have law : executeFor P (tapeTicks n) s = (Draw.fairBits n).map (tapeOut s) := by
    rw [← tapeLaw_fair]
    exact call.call.law
  refine ⟨z, j, variable_segment law (fun w => (run w).1.run_eq) (fun w => (run w).1.bound),
    safe, fun w => ?_⟩
  obtain ⟨pc, _, ready, _, fr⟩ := data w
  have path := (run w).1
  have lu := place.left.low
  have lv := place.right.low
  have keep (i : ℕ) (hi : i = 206 ∨ i = 208) : (z w).mem i = (tapeOut s w).mem i := by
    apply path.frame
    rw [mem_writes, mem_scratch, mem_computing, mem_folding]
    omega
  have mem := call.call.physical (tapeLaw_mem w)
  obtain ⟨_, _, ct, peak, space⟩ := safe _ le_rfl _ mem
  have last := path.prefix_safe _ le_rfl (z w) (by rw [path.run_eq]; simp)
  have clock := path.time_bound
  have peak' := last.2.2.2.1
  refine ⟨path, (run w).2, by rw [path.pc, pc],
    ⟨path.result.regs.toArgs, (keep 206 (.inl rfl)).trans ready.start,
      (keep 208 (.inr rfl)).trans ready.stop⟩, fr.union_trans path.frame, ?_, ?_⟩
  · unfold sampledTime
    omega
  · unfold baseline at peak' peak space ⊢
    unfold sampledTime
    omega

#print axioms sampled
#print axioms variable_segment
#print axioms full_tape_targets

end CVPRelease.WarmTargets
