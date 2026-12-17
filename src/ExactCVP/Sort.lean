import ExactCVP.Base
import ExactCVP.SortCount
import ExactCVP.SortScatter
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-! Stable counting sort for keys that have already been computed.
The machine code is in SortCode. It leaves the first row of counts,
a second row of starting offsets, and finally the original indices.
The four passes read no initial contents of the destination. -/

/-- Finish an existing histogram, retaining its cells and all input registers. -/
theorem sortFinish_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (hist : Hist m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w (.seq sortEndsCode sortScatterCode) m (3 + (C*10+3) + (3 + (u*14+3)))
      (temps ∪ rg (dst+C) (C+u)) (fun z => SortedAt z dst C f) := by
  have ends := sortEnds_run (w := w) buckets dp hist (by omega) (by omega) (by omega)
  have sub : temps ∪ rg (dst+C) C ⊆ temps ∪ rg (dst+C) (C+u) :=
    Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (Nat.le_add_right ..))
  apply (ends.mono sub le_rfl (fun _ _ h => h)).seq_same
  rintro s fr ⟨hist', ends'⟩
  exact sortScatter_run range
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high (by omega) keys) hist' ends' high sep (by omega)

/-- The separate costs of scanning buckets and positions also work for
    empty inputs and for more buckets than positions. -/
theorem sort_run_cost {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w sortCode m (16*C + 25*u + 24) (temps ∪ rg dst (C+C+u))
      (fun z => SortedAt z dst C f) := by
  have count := sortHist_run (w := w) range size buckets sp dp keys high sep (by omega)
  have rest := count.seq (t₂ := .seq sortEndsCode sortScatterCode)
    (j := 3 + (C*10+3) + (3 + (u*14+3))) (F := temps ∪ rg (dst+C) (C+u))
    (next := fun z => SortedAt z dst C f) (by
      intro s fr hist
      exact sortFinish_run range
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
        (sortKeepKeys fr high sep keys) hist high sep top)
  apply rest.mono _ (by omega) (fun _ _ h => h)
  intro a ha
  simp only [Finset.mem_union, mem_rg, mem_temps] at ha ⊢
  omega

/-- Linear bound for a single bounded matching trial. Positivity is not
    needed by the more general two-parameter cost theorem above. -/
theorem sort_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (_ : 0 < u) (_ : 0 < C) (le : C ≤ u) (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w sortCode m (41*(u+1)) (temps ∪ rg dst (C+C+u))
      (fun z => SortedAt z dst C f) :=
  (sort_run_cost range size buckets sp dp keys high sep top).mono
    (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

end Pilot.B
