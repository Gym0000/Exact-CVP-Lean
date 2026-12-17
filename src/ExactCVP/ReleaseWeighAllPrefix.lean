import ExactCVP.ReleaseWeighAllTable

/-!
# Calling the inclusive prefix builder

Only after all Gaussian calls have returned do we install 200, 201 and 202.
Those words can have arbitrary values at the entry to either program.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- A third disjoint array of N cells for the inclusive sums. -/
structure FullLayout (W : Window) (a d c N : ℕ) : Prop extends Layout W a d N where
  cumulative : 257 < c
  srcApart : apart a (2*N) c N
  dstApart : apart d N c N
  cumEnd : c + N ≤ W.hi

def bridge : Text :=
  block [.const r[20] 0, .add r[200] r[222] r[20],
    .add r[201] r[223] r[20], .add r[202] r[221] r[20]]

def bridgeWrites : Finset ℕ := {20, 200, 201, 202}

def fullText : Text := .seq text (.seq bridge Prefix.prefixText)

def fullWrites (d c N : ℕ) := writes d N ∪ rg c N

def fullTicks (N b : ℕ) := N * (201*b + 572) + 23

theorem fullTicks_eq (N b : ℕ) :
    fullTicks N b = ticks N b + (4 + Prefix.prefixCost N) := by
  unfold ticks fullTicks Prefix.prefixCost
  ring

theorem full_size : (lowered fullText).size = 184 := rfl
theorem full_clean : coinFree (lowered fullText) = true := rfl

variable {W : Window} {m u : Memory} {N a d c b : ℕ} {v : Fin N → Fraction} {Q : Fraction}
    {hN : 0 < N}

/-- The list passed to the existing inclusive prefix contract. -/
def weights (T : Suffix.Table N) := List.ofFn (lookup T)

@[simp] theorem length_weights (T : Suffix.Table N) : (weights T).length = N :=
  List.length_ofFn

theorem sum_weights (T : Suffix.Table N) : (weights T).sum = Suffix.total T := by
  rw [weights, List.sum_ofFn, Suffix.total_eq_sum]

theorem weights_bound (v : Fin N → Fraction) (hN : 0 < N) (Q : Fraction) (b : ℕ) (hQ : 0 < Q.value) :
    ∀ x ∈ weights (build (values v) hN Q.value b), x < 2^(b+1) := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.size_le.mp (IntegerTable.lookup_size (values v) hN Q.value b hQ i)

theorem Result.words (r : Result a d b v hN Q m) :
    WordsAt m d (Prefix.encode (weights (build (values v) hN Q.value b))) := by
  intro i
  have hi : i.val < N := by simpa using i.isLt
  change m (d+i.val) = (Prefix.encode (weights (build (values v) hN Q.value b)))[i.val]'i.isLt
  simp only [Prefix.encode, List.getElem_map, weights, List.getElem_ofFn, Int.ofNat_eq_natCast]
  exact r.cell ⟨i.val, hi⟩

theorem FullLayout.prefixLayout (s : FullLayout W a d c N) : Prefix.Layout W d c N :=
  ⟨s.dst, s.cumulative, s.dstApart, s.writeEnd, s.cumEnd⟩

theorem bridge_run (s : FullLayout W a d c N) (input : Inputs m a d b v Q)
    (addr : m 223 = (c : ℤ)) :
    Runs W bridge m 4 bridgeWrites (fun u => Prefix.Descriptor u d c N) := by
  have room : 256 < W.hi := s.toSegment.room
  have dc := s.writeEnd
  have cc := s.cumEnd
  have wn : addressBits N ≤ (W.env 0).width := address_word s.toSegment.count
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wc : addressBits c ≤ (W.env 0).width := address_word (i := c) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, input.count, input.destination, addr, wn, wd, wc,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [bridgeWrites, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input.count, input.destination, addr]

/-- The suffix after table construction cannot overwrite a weight, a score,
the minimum, or the original descriptor. -/
theorem Result.after_prefix (r : Result a d b v hN Q m) (s : FullLayout W a d c N)
    (fr : SameOutside (bridgeWrites ∪ Prefix.writes c N) m u) :
    Result a d b v hN Q u := by
  have high := s.high
  have dst := s.dst
  have cum := s.cumulative
  have sep := s.srcApart
  have other := s.dstApart
  unfold apart at sep other
  have same (k : ℕ) (lo : 203 ≤ k) (hi : k < 256) : u k = m k := by
    apply fr
    simp only [Finset.mem_union, bridgeWrites, Finset.mem_insert, Finset.mem_singleton,
      Prefix.mem_writes]
    omega
  have unchanged (k : ℕ) (inside : (a ≤ k ∧ k < a+2*N) ∨ (d ≤ k ∧ k < d+N)) :
      u k = m k := by
    apply fr
    simp only [Finset.mem_union, bridgeWrites, Finset.mem_insert, Finset.mem_singleton,
      Prefix.mem_writes]
    omega
  obtain ⟨j, best, eq⟩ := r.best
  refine ⟨⟨⟨(same _ (by decide) (by decide)).trans r.inputs.base,
    (same _ (by decide) (by decide)).trans r.inputs.count,
    fun i => (unchanged _ (by omega)).trans (r.inputs.num i),
    fun i => (unchanged _ (by omega)).trans (r.inputs.den i)⟩, ?_⟩,
    ⟨j, ⟨(same _ (by decide) (by decide)).trans best.num,
      (same _ (by decide) (by decide)).trans best.den⟩, eq⟩,
    fun i => (unchanged _ (by omega)).trans (r.cell i)⟩
  exact ⟨(same _ (by decide) (by decide)).trans r.inputs.precision,
    (same _ (by decide) (by decide)).trans r.inputs.scaleNum,
    (same _ (by decide) (by decide)).trans r.inputs.scaleDen,
    (same _ (by decide) (by decide)).trans r.inputs.destination⟩

#print axioms bridge
#print axioms fullText
#print axioms weights
#print axioms bridge_run
#print axioms Result.after_prefix

end CVPRelease.WeighAll
