import ExactCVP.ReleaseWeighAllPrefix

/-!
# The cumulative program and ticket intervals

The inclusive totals are computed from the newly written weight array.
The original array of rational scores and both output arrays coexist at return.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

variable {W : Window} {m u : Memory} {N a d c b w t : ℕ} {v : Fin N → Fraction} {Q : Fraction}
    {hN : 0 < N}

/-- The final memory, including the total and the prefix library's certificate. -/
structure FullResult (a d c b : ℕ) (v : Fin N → Fraction) (hN : 0 < N) (Q : Fraction) (m : Memory) : Prop where
  table : Result a d b v hN Q m
  address : m 223 = (c : ℤ)
  total : m 25 = (Suffix.total (build (values v) hN Q.value b) : ℤ)
  sums : ∃ entry, Prefix.PrefixResult entry d c (weights (build (values v) hN Q.value b)) m

theorem FullResult.cell (r : FullResult a d c b v hN Q m) (i : Fin N) :
    m (c+i.val) = (((weights (build (values v) hN Q.value b)).take (i.val+1)).sum : ℤ) := by
  obtain ⟨_, p⟩ := r.sums
  exact p.cell (by simp)

theorem FullResult.last (r : FullResult a d c b v hN Q m) :
    m (c+(N-1)) = m 25 := by
  obtain ⟨_, p⟩ := r.sums
  have ne : weights (build (values v) hN Q.value b) ≠ [] :=
    List.length_pos_iff.mp (by simpa using hN)
  simpa only [length_weights] using p.last ne

theorem FullResult.tickets (r : FullResult a d c b v hN Q m) {k : ℕ}
    (hk : k < Suffix.total (build (values v) hN Q.value b)) :
    ∃! i, Prefix.TicketCell m c N k i := by
  obtain ⟨_, p⟩ := r.sums
  rw [← sum_weights] at hk
  simpa only [length_weights] using p.tickets hk

theorem FullResult.ticket_iff (r : FullResult a d c b v hN Q m) (k : ℕ) (i : Fin N) :
    let T := build (values v) hN Q.value b
    let low := Prefix.mass (weights T) i.val
    Prefix.TicketCell m c N k i.val ↔ low ≤ k ∧ k < low + lookup T i := by
  obtain ⟨_, p⟩ := r.sums
  have hi : i.val < (weights (build (values v) hN Q.value b)).length := by simp
  simpa only [weights, List.length_ofFn, List.getElem_ofFn] using p.ticket_iff (t := k) hi

/-- After the descriptor has been installed, a real call to prefixText
needs only one additional data bit above b. -/
theorem prefix_run (s : FullLayout W a d c N) (hQ : 0 < Q.value) (wide : b+1 ≤ W.width)
    (desc : Prefix.Descriptor m d c N)
    (src : WordsAt m d (Prefix.encode (weights (build (values v) hN Q.value b)))) :
    Runs W Prefix.prefixText m (Prefix.prefixCost N) (Prefix.writes c N)
      (Prefix.PrefixResult m d c (weights (build (values v) hN Q.value b))) := by
  have pass := Prefix.prefix_run (w := W) (p := d) (q := c)
    (by simpa using s.prefixLayout) (by simpa using desc) src (weights_bound v hN Q b hQ) wide
  simpa only [length_weights] using pass

theorem finish_run (s : FullLayout W a d c N) (hQ : 0 < Q.value) (wide : b+1 ≤ W.width)
    (r : Result a d b v hN Q m) (addr : m 223 = (c : ℤ)) :
    Runs W (.seq bridge Prefix.prefixText) m (4 + Prefix.prefixCost N)
      (bridgeWrites ∪ Prefix.writes c N) (FullResult a d c b v hN Q) := by
  have dst := s.dst
  have cum := s.cumulative
  apply (bridge_run s r.inputs addr).seq
  intro u f desc
  have source := wordsAt_frame r.words f (by
    apply Finset.disjoint_left.mpr
    simp only [bridgeWrites, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    intro k hit inside
    omega)
  apply (prefix_run s hQ wide desc source).result
  intro z g out
  have fr := f.union_trans g
  refine ⟨r.after_prefix s fr, (fr 223 ?_).trans addr, ?_, u, out⟩
  · simp only [Finset.mem_union, bridgeWrites, Finset.mem_insert, Finset.mem_singleton,
      Prefix.mem_writes]
    omega
  · rw [out.total, sum_weights]

theorem full_inclusion (d c N : ℕ) :
    writes d N ∪ (bridgeWrites ∪ Prefix.writes c N) ⊆ fullWrites d c N := by
  intro k hk
  simp only [Finset.mem_union, mem_writes, Prefix.mem_writes, bridgeWrites,
    Finset.mem_insert, Finset.mem_singleton] at hk
  simp only [fullWrites, Finset.mem_union, mem_writes, mem_rg]
  omega

/-- Both output arrays and the total in one execution. The only extra
input register beyond the two-pass contract is 223. -/
theorem full_runs (s : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs m a d b v Q)
    (addr : m 223 = (c : ℤ)) :
    Runs W fullText m (fullTicks N b) (fullWrites d c N) (FullResult a d c b v hN Q) := by
  have small := (width_small w t b).trans wide
  have env : width w t b ≤ (W.env 0).width := wide.trans (by simp [Window.env]; omega)
  have first := runs s.toLayout env hN hQ hv ht hb input
  have dst := s.dst
  have both := first.seq (fun _ f r => finish_run s hQ (by omega) r
    ((f 223 (by rw [mem_writes]; omega)).trans addr))
  rw [fullTicks_eq]
  exact both.mono (full_inclusion d c N) le_rfl (fun _ _ result => result)

#print axioms fullTicks
#print axioms full_runs
#print axioms FullResult.cell
#print axioms FullResult.last
#print axioms FullResult.tickets
#print axioms FullResult.ticket_iff

end CVPRelease.WeighAll
