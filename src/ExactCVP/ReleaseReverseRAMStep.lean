import ExactCVP.ReleaseReverseRAMData

/-! # A complete physical iteration on the actual suffix -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

/-- The call starts after 251 has been decremented, while 249 still
points at the record for i. This predicate is derived by `prepare_ready`. -/
abbrev Ready (W : Window) (x : Problem d r D k w p) (a : Bases) (H Y : ℕ)
    (i : Fin k) (m : Memory) :=
  CenterRAM.Ready W m (rowAt a.rows (15*d+r) k (i.val+1)) a.vec a.src w p H Y
    x.A x.M x.J x.hk x.t x.Q x.y x.tape i

theorem prepare_ready (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (i : Fin k) (h : Invariant x a (i.val+1) m) :
    Runs W prepare m 13 prepWrites (fun u =>
      Registers a (15*d+r) (rowAt a.rows (15*d+r) k (i.val+1)) i.val w p u ∧
      Ready W x a H Y i u) := by
  apply (prepare_run b i (g.fields.width i) h.regs (h.pairs i)).result
  rintro u fr ⟨regs, ctrl⟩
  have stat := h.toStatic.frame b.toSeparate
    (fr.mono (prep_subset.trans Finset.subset_union_left))
  refine ⟨regs, g.fields, g.suffixBits, g.precision, g.reservation, b.atRow i,
    ?_, ctrl, b.srcHigh, stat.tags, b.srcEnd, b.wide⟩
  apply CenterRAM.resident_iff.mpr
  refine ⟨regs.dim, regs.rowPtr, regs.vecPtr, ?_, ?_⟩
  · have row := stat.rows i
    rw [x.row_eq] at row
    exact row
  · intro j
    refine (fr _ ?_).trans (h.history i j)
    have high := b.vecHigh
    intro hj
    have := prep_low hj
    omega

/-- Exactly one word in the high array can change. The value used for
the store, center, attempts and cursor refer to this same return state. -/
structure StepResult (x : Problem d r D k w p) (a : Bases) (H Y : ℕ)
    (i : Fin k) (m : Memory) : Prop where
  next : Invariant x a i.val m
  sample : CenterRAM.Coordinate w p a.src (Y + centerGrowth (15*d+r) H p) x.q x.c x.tape i m
  stored : m (a.vec+i.val) = m 244
  small : bits (m 244) ≤ Y + outputGrowth (15*d+r) H p

theorem Invariant.advance (b : Separate a (15*d+r) k w p) (i : Fin k)
    (h : Invariant x a (i.val+1) m) (fr : SameOutside (oneWrites (a.vec+i.val)) m u)
    (regs : Registers a (15*d+r) (rowAt a.rows (15*d+r) k i.val) i.val w p u)
    (value : u (a.vec+i.val) = x.out i) : Invariant x a i.val u := by
  refine ⟨h.toStatic.frame b (fr.mono (one_subset _ i)), regs, fun j => ?_⟩
  by_cases eq : j = i
  · subst j
    rw [ite_eq_left (le_refl _)]
    exact value
  · have ne : j.val ≠ i.val := fun he => eq (Fin.ext he)
    have high := b.vecHigh
    have keep : u (a.vec+j.val) = m (a.vec+j.val) := by
      apply fr
      rw [oneWrites, Finset.mem_union, Finset.mem_singleton]
      rintro (hit | hit)
      · have := bank_bound hit
        omega
      · omega
    simp only [keep, h.cells, show i.val+1 ≤ j.val ↔ i.val ≤ j.val by omega]

private theorem retained (b : Separate a (15*d+r) k w p) (i : Fin k)
    (fr : SameOutside (finishWrites (a.vec+i.val)) m u)
    (s : CenterRAM.Coordinate w p a.src (Y + centerGrowth (15*d+r) H p) x.q x.c x.tape i m)
    (tags : Pilot.B.Tagged u a.src (List.ofFn x.tape)) :
    CenterRAM.Coordinate w p a.src (Y + centerGrowth (15*d+r) H p) x.q x.c x.tape i u := by
  have high := b.vecHigh
  have keep (j : ℕ) (lo : 222 ≤ j) (hi : j ≤ 246) : u j = m j := by
    apply fr
    simp only [finishWrites, saveWrites, nextWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have num := keep 222 (by decide) (by decide)
  have den := keep 223 (by decide) (by decide)
  exact ⟨⟨num.trans s.center.num, den.trans s.center.den, by rw [num]; exact s.center.numBits,
    by rw [den]; exact s.center.denBits⟩,
    (keep 244 (by decide) (by decide)).trans s.value,
    (keep 246 (by decide) (by decide)).trans s.attempts,
    (keep 225 (by decide) (by decide)).trans s.cursor, tags⟩

/-- The proof composes the real loads and chunk arithmetic, the entire
center and scalar text, the indirect store, and the row advance. -/
theorem one_step (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (i : Fin k) (h : Invariant x a (i.val+1) m) :
    Runs W body m (bodyTicks (15*d+r) H Y p) (oneWrites (a.vec+i.val))
      (StepResult x a H Y i) := by
  have sub : CenterRAM.callWrites ⊆ bankWrites := Finset.subset_union_left
  have all : prepWrites ∪ (CenterRAM.callWrites ∪ finishWrites (a.vec+i.val)) ⊆
      oneWrites (a.vec+i.val) :=
    Finset.union_subset (prep_subset.trans Finset.subset_union_left)
      (Finset.union_subset (sub.trans Finset.subset_union_left) (finish_subset _))
  refine Runs.mono (post := StepResult x a H Y i) ?_ all le_rfl (fun _ _ v => v)
  unfold body bodyTicks
  apply (prepare_ready b g i h).seq
  rintro u fr ⟨regs, ready⟩
  apply (CenterRAM.program_call ready).seq
  rintro v fv ⟨s, small⟩
  have rv := regs.frame (u := v) fun j lo hi => CenterRAM.call_preserved fv j lo (by omega)
  apply (finish_run b x.hk i rv small).result
  rintro z fz ⟨rz, val⟩
  have frame := (fr.union_trans (fv.union_trans fz)).mono all
  have next := h.advance b.toSeparate i frame rz (val.trans s.value)
  have keep : z 244 = v 244 := by
    apply fz
    have := b.vecHigh
    simp only [finishWrites, saveWrites, nextWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  exact ⟨next, retained b.toSeparate i fz s next.tags, val.trans keep.symm, keep.symm ▸ small⟩

#print axioms prepare_ready
#print axioms Invariant.advance
#print axioms one_step

end CVPRelease.ReverseRAM
