import ExactCVP.ReleaseWarmClearTagged

/-! # Variable-time composition around the actual fair warm sampler -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (Bases)
open LinftySVP.Algorithm (run_add)
open TapeRAM (Tape tapeTicks image)

variable {W : Window} {P : Program} {x a : State} {d : Bases} {f m n b : ℕ}
  {B : Basis m n} {t : Fin m → ℚ}

/-- A fixed prelude and suffix around a labelled segment. In particular
the host continues after each path's own stopping time. -/
theorem surround {α : Type} {μ : PMF α} {v z : α → State} {j : α → ℕ} {i k M : ℕ}
    (first : run P i x = PMF.pure a)
    (middle : Flow.Segment P a M (μ.map fun w => Flow.Exit.mk w (v w) (j w)))
    (last : ∀ w, run P k (v w) = PMF.pure (z w)) :
    Flow.Segment P x (i+M+k) (μ.map fun w => Flow.Exit.mk w (z w) (i+j w+k)) := by
  have member (w : α) (hw : w ∈ μ.support) :
      Flow.Exit.mk w (v w) (j w) ∈ (μ.map fun r => Flow.Exit.mk r (v r) (j r)).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨w, hw, rfl⟩
  have le (w : α) (hw : w ∈ μ.support) : j w ≤ M := middle.bounded _ (member w hw)
  constructor
  · intro e he
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact Nat.add_le_add_right (Nat.add_le_add_left (le w hw) _) _
  · intro e he
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    change z w ∈ (run P (i+j w+k) x).support
    rw [run_add, run_add, first, PMF.pure_bind]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v w, middle.physical _ (member w hw),
      by rw [last w]; simp⟩
  · intro fuel enough
    conv_lhs => rw [← Nat.add_sub_of_le (show i ≤ fuel by omega), run_add, first,
      PMF.pure_bind, middle.resume (fuel-i) (by omega)]
    rw [PMF.bind_map, PMF.bind_map]
    apply Flow.bind_on
    intro w hw
    change run P (fuel-i-j w) (v w) = run P (fuel-(i+j w+k)) (z w)
    have := le w hw
    conv_lhs => rw [← Nat.add_sub_of_le (show k ≤ fuel-i-j w by omega), run_add, last w,
      PMF.pure_bind]
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]

def sampledTicks (m n b : ℕ) := 2 + (tapeTicks n + WarmTargets.ticks m n b) + ticks m n
def elapsed (m n j : ℕ) := 2 + (tapeTicks n + j) + ticks m n

def sampledWrites (d : Bases) (f m n : ℕ) :=
  (({209} : Finset ℕ) ∪ WarmTargets.sampledWrites d m n) ∪ footprint f m n

def sampledCost (d : Bases) (f m n b hi L : ℕ) :=
  (window f m n b).unit L * (2 + ticks m n) + WarmTargets.sampledTime d m n b hi L

theorem sampled_keeps {s u : Memory} (place : WarmTargets.Layout W d m n)
    (fr : SameOutside (WarmTargets.sampledWrites d m n) s u)
    (i : ℕ) (hi : i = 209 ∨ i = 213) : u i = s i := by
  have := place.left.low
  have := place.right.low
  have := place.tape.low
  apply fr
  simp only [WarmTargets.sampledWrites, TapeRAM.tapeWrites, TapeRAM.descriptors,
    TapeRAM.writerRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    WarmTargets.mem_writes, WarmTargets.mem_scratch, WarmTargets.mem_computing,
    WarmTargets.mem_folding]
  omega

/-- One labelled execution. The two deterministic phases are separated by
the actual sampling call. The warm computation can take different times
on different tapes. -/
structure SamplePath (hi f b : ℕ) (d : Bases) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (P : Program) (x a v z : State) (j : ℕ) : Prop where
  warm : WarmTargets.Placed hi b d B t w P (TapeRAM.tapeOut a w) v j
  clear : Placed d f b B t w P v z
  pc : z.pc = x.pc + 421
  frame : SameOutside (sampledWrites d f m n) x.mem z.mem
  clock : z.time ≤ x.time + sampledCost d f m n b hi P.length
  peak : z.peak ≤ TapeRAM.baseline x + 2 * sampledCost d f m n b hi P.length

/-- Each output is indexed by one original fair tape. Neither target nor
the shift receives a second independent sample. -/
theorem full_sampled (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (apart : WarmTargets.TapeApart d m n) (fields : WarmTargets.Widths b B t)
    (regs : WarmTargets.Regs x.mem d n m) (mat : WarmTargets.MatrixAt x.mem d.matrix B)
    (tgt : WarmTargets.ArrayAt x.mem d.target t) (free : x.mem 213 = (f : ℤ))
    (live : x.halted = false) (here : At P x.pc (image sampled x.pc)) :
    ∃ (a : State) (v z : Tape n → State) (j : Tape n → ℕ),
      Flow.Segment P x (sampledTicks m n b)
        ((Draw.fairBits n).map fun w => Flow.Exit.mk w (z w) (elapsed m n (j w))) ∧
      CacheRAM.Charged (window f m n b) P x a save 2 2 {209} (fun s => s 209 = (m : ℤ)) ∧
      TapeRAM.PrefixSafe P a (tapeTicks n) (TapeRAM.tapeCost n (TapeRAM.addrWidth d.tape n P.length))
        (TapeRAM.tapeWrites d.tape n) ∧
      ∀ w, SamplePath W.hi f b d B t w P x a (v w) (z w) (j w) := by
  have ext := extended place alloc b
  obtain ⟨_, path, height⟩ := save_exact (save_room ext) ext.count regs.count
  have start : At P x.pc (image save x.pc) := here.first
  obtain ⟨a, head⟩ := CacheRAM.charge (post := fun s => s 209 = (m : ℤ)) path height
    (show (lowered save).size = 2 from rfl) live start
  obtain ⟨args, matrix, target, ptr⟩ := saved_inputs place head.frame regs mat tgt free
  have body : At P a.pc (image (.seq WarmTargets.sampled text) a.pc) := by
    rw [head.next]
    exact here.second
  obtain ⟨v, j, seg, safe, exits⟩ :=
    WarmTargets.full_tape_targets place apart fields args matrix target head.live (P := P) body.first
  have suffix (w : Tape n) : At P (v w).pc (code (v w).pc) := by
    rw [(exits w).2.2.1]
    exact body.second
  have cases (w : Tape n) : ∃ z, Placed d f b B t w P (v w) z := by
    obtain ⟨warm, _, _, _, fr, _, _⟩ := exits w
    exact placed place alloc warm.result fields.matrix
      ((sampled_keeps place fr 209 (.inl rfl)).trans head.result)
      ((sampled_keeps place fr 213 (.inr rfl)).trans ptr) warm.live (suffix w)
  choose z clear using cases
  have segment := surround head.deterministic seg (fun w => (clear w).deterministic)
  refine ⟨a, v, z, j, segment, head, safe, fun w => ?_⟩
  obtain ⟨warm, _, pc, _, fr, clock, _⟩ := exits w
  have startTime := head.time_bound (Pilot.B.drawPlacement_end start (by decide))
  have endTime := (clear w).time_bound (Pilot.B.drawPlacement_end (suffix w) (by decide))
  have time : (z w).time ≤ x.time + sampledCost d f m n b W.hi P.length := by
    rw [sampledCost, Nat.mul_add]
    omega
  have hw : w ∈ (Draw.fairBits n).support := by
    rw [← TapeRAM.tapeLaw_fair]
    exact TapeRAM.tapeLaw_mem w
  have mem : z w ∈ (run P (elapsed m n (j w)) x).support :=
    segment.physical _ ((PMF.mem_support_map_iff ..).mpr ⟨w, hw, rfl⟩)
  have growth := TapeRAM.run_growth mem
  refine ⟨warm, clear w, ?_, (head.frame.union_trans fr).union_trans (clear w).frame, time, ?_⟩
  · rw [(clear w).next, pc, head.next]
  · unfold TapeRAM.baseline at growth ⊢
    omega

#print axioms surround
#print axioms full_sampled

end CVPRelease.WarmClear
