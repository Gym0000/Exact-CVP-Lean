import ExactCVP.ReleaseBatchSetupCompute

/-! A charged identity and the exact physical entry to the encoder. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : Memory} {W : Window}

theorem mem_prepare {i : ℕ} : i ∈ prepareWrites free m r n ↔
    i ∈ beginWrites ∨ (120 ≤ i ∧ i < 126 ∨ i = 215 ∨ i = 256) ∨
    a free m r n ≤ i ∧ i < a free m r n + r*r ∨ i ∈ linkWrites := by
  simp only [prepareWrites, Finset.mem_union, ShortestRAM.mem_unitsWrites, or_assoc]

theorem prepare_keeps (hi : 258 ≤ free) (fr : SameOutside (prepareWrites free m r n) s u)
    (i : ℕ) (cond : i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 235 ∨ i = 239 ∨
      240 ≤ i ∧ i < 256 ∨ 258 ≤ i ∧ i < a free m r n ∨ a free m r n + r*r ≤ i) :
    u i = s i := by
  have high : free ≤ a free m r n := by unfold a score; omega
  apply fr
  simp only [mem_prepare, beginWrites, linkWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Registers.prepare (h : Registers x free m r n e s) (hi : 258 ≤ free)
    (fr : SameOutside (prepareWrites free m r n) s u) : Registers x free m r n e u := by
  constructor <;> rw [prepare_keeps hi fr _ (by omega)]
  all_goals first | exact h.rows | exact h.cols | exact h.base | exact h.denom | exact h.next |
    exact h.original

/-- All input registers are retained and the first square has been written.
The target and the reply slots still have their original clean contents. -/
theorem prepare_exact (h : Entry x free n e X Q s) (room : p free m r n ≤ W.hi) :
    ∃ t, ExactRun W prepare s t (prepareTicks r) (prepareWrites free m r n) ∧
      Issued.Entry x (a free m r n) (fields free m r n) (p free m r n) e 0 X 1 t ∧
      Registers x free m r n e t ∧ Guest.Clean (a free m r n + r*r) t := by
  have hi := h.freeHigh
  have lower : free + m + (r+k n) = a free m r n := (Nat.add_assoc ..).symm
  have sq := square_end free m r n
  have endSq := h.layout.rightEnd
  obtain ⟨b, first, args⟩ := begin_exact h.toRegisters hi
    (show a free m r n ≤ W.hi by omega)
  obtain ⟨c, loop, units, count⟩ := ShortestRAM.units_exact (by omega)
    (show a free m r n + r*r ≤ W.hi by omega) (by omega : r+k n ≤ W.hi)
    args.base args.rank args.shots
  rw [units_one] at units
  have keep (i : ℕ) (ok : i = 214 ∨ i = 222 ∨ i = 230 ∨ i = 231) : c i = b i :=
    loop.frame i (by rw [ShortestRAM.mem_unitsWrites]; omega)
  have zero := (keep 222 (by decide)).trans args.zero
  obtain ⟨t, last, ptr⟩ := link_exact
    ((keep 230 (by decide)).trans ((first.frame 230 (by decide)).trans h.rows))
    ((keep 231 (by decide)).trans ((first.frame 231 (by decide)).trans h.cols))
    zero ((keep 214 (by decide)).trans args.base) count hi room
  have pre := (first.enlarge (Finset.subset_union_left (s₂ := ShortestRAM.unitsWrites
    (a free m r n) r))).seq (loop.toExactRun.enlarge Finset.subset_union_right)
  have path : ExactRun W prepare s t (prepareTicks r) (prepareWrites free m r n) :=
    (pre.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right)
  have reg := h.toRegisters.prepare hi path.frame
  have clean : Guest.Clean (a free m r n + r*r) t :=
    fun i above => (prepare_keeps hi path.frame i (by omega)).trans (h.clean i (by omega))
  refine ⟨t, path, ⟨⟨⟨reg.rows, reg.cols, reg.base, ptr.right, ptr.dest, reg.denom⟩, ?_, ?_⟩,
    ptr.wire, (last.frame 222 (by decide)).trans zero, ptr.saved, fun i ge => clean i (by omega)⟩,
    reg, clean⟩
  · intro i j
    have := Edge.flat_bound i j
    have := h.high
    have := h.below
    exact (prepare_keeps hi path.frame _ (by omega)).trans (h.matrix i j)
  · intro i j
    exact (last.frame _ (by simp [linkWrites]; omega)).trans (units i j)

theorem prepare_runs (h : Entry x free n e X Q s) (room : p free m r n ≤ W.hi) :
    Runs W prepare s (prepareTicks r) (prepareWrites free m r n) (fun u =>
      Issued.Entry x (a free m r n) (fields free m r n) (p free m r n) e 0 X 1 u ∧
      Registers x free m r n e u ∧ Guest.Clean (a free m r n + r*r) u) := by
  obtain ⟨_,path,post⟩ := prepare_exact h room
  exact path.runs post

#print axioms prepare_exact
#print axioms prepare_runs

end CVPRelease.BatchSetup
