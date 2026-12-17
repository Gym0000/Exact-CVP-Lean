import ExactCVP.ReleaseWeighAllRead

/-!
# A pass over the score array

The body receives the actual two loaded fields. Its write set is separate
from the traversal's, so the count and index survive even a long row call.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

def scan (body : Text) : Text :=
  .seq start (.whilePos r[32] (.seq fetch (.seq body advance)))

/-- Includes both indirect loads, address arithmetic, all counter operations,
the back edges and the final transfer. -/
def scanCost (N k : ℕ) := 3 + (N * ((5 + (k + 2)) + 3) + 3)

/-- The body of the scan cannot modify its source, descriptor or counters. -/
structure Preserves (a N : ℕ) (E : Finset ℕ) : Prop where
  base : 220 ∉ E
  count : 221 ∉ E
  cells : ∀ k, a ≤ k → k < a+2*N → k ∉ E
  cursor : ∀ k, 32 ≤ k → k ≤ 34 → k ∉ E

/-- The invariant of the body survives both loads and the counter updates. -/
def Stable (K : ℕ → Memory → Prop) : Prop :=
  ∀ i m u, SameOutside walkWrites m u → K i m → K i u

variable {W : Window} {a N i j : ℕ} {m u : Memory} {v : Fin N → Fraction} {E : Finset ℕ}

theorem Source.frame (src : Source m a v) (high : 257 < a) (keep : Preserves a N E)
    (fr : SameOutside (walkWrites ∪ E) m u) : Source u a v := by
  have same (k : ℕ) (lo : a ≤ k) (hi : k < a+2*N) : u k = m k := by
    apply fr
    rw [Finset.mem_union, mem_walkWrites]
    exact not_or.mpr ⟨by omega, keep.cells k lo hi⟩
  exact ⟨(fr 220 (by simp [keep.base])).trans src.base,
    (fr 221 (by simp [keep.count])).trans src.count,
    fun l => (same _ (by omega) (by omega)).trans (src.num l),
    fun l => (same _ (by omega) (by omega)).trans (src.den l)⟩

theorem Cursor.frame (c : Cursor i j m) (keep : Preserves a N E) (fr : SameOutside E m u) :
    Cursor i j u :=
  ⟨(fr 32 (keep.cursor _ le_rfl (by decide))).trans c.left,
    (fr 33 (keep.cursor _ (by decide) (by decide))).trans c.index,
    (fr 34 (keep.cursor _ (by decide) le_rfl)).trans c.one⟩

/-- A traversal with an arbitrary body and a uniform upper bound for each invocation.
The invariant starts at zero, with no conditions on the scratch registers. -/
theorem scan_run {body : Text} {k : ℕ} {K : ℕ → Memory → Prop}
    (s : Segment W a N) (src : Source m a v)
    (wide : ∀ i, fieldBits (v i) ≤ (W.env 0).width) (keep : Preserves a N E)
    (init : K 0 m) (stable : Stable K)
    (round : ∀ i : Fin N, ∀ u : Memory, u 33 = (i.val : ℤ) → Score (v i) u →
      K i.val u → Runs W body u k E (K (i.val+1))) :
    Runs W (scan body) m (scanCost N k) (walkWrites ∪ E)
      (fun u => Cursor N 0 u ∧ K N u) := by
  let F := walkWrites ∪ E
  have sub : walkWrites ⊆ F := Finset.subset_union_left
  have sub' : E ⊆ F := Finset.subset_union_right
  have ctrl : ctl ∈ walkWrites := mem_walkWrites.mpr (.inr (.inr rfl))
  let I : ℕ → Memory → Prop := fun j u =>
    ∃ i, i + j = N ∧ Cursor i j u ∧ SameOutside F m u ∧ K i u
  have first : Runs W start m 3 F (I N) := by
    apply (start_run s src).mono sub le_rfl
    exact fun u f c => ⟨0, Nat.zero_add _, c, f.mono sub, stable 0 _ _ f init⟩
  apply first.seq_same
  intro u _ hu
  suffices loop : Runs W (.whilePos r[32] (.seq fetch (.seq body advance))) u
      (N * ((5 + (k + 2)) + 3) + 3) F (I 0) by
    apply loop.result
    rintro z _ ⟨i, eq, c, _, h⟩
    obtain rfl : i = N := by omega
    exact ⟨c, h⟩
  refine Runs.countdown (I := I) s.room (sub ctrl) s.count hu ?_ ?_ ?_
  · rintro j z ⟨i, _, c, _⟩
    exact c.left
  · rintro j z ⟨i, eq, c, f, h⟩
    have fc := (SameOutside.refl walkWrites z).update ctrl 1
    refine ⟨i, eq, ?_, f.update (sub ctrl) 1, stable _ _ _ fc h⟩
    constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, c.left, c.index, c.one]
  · rintro j z _ ⟨i, eq, c, f, h⟩
    have hi : i < N := by omega
    have read : Runs W fetch z 5 F
        (fun y => Score (v ⟨i, hi⟩) y ∧ Cursor i (j+1) y ∧ K i y) := by
      apply (fetch_run s (src.frame s.high keep f) hi c (wide _)).mono sub le_rfl
      exact fun y g out => ⟨out.1, out.2, stable i _ _ g h⟩
    apply read.seq_same
    rintro y fy ⟨score, cy, hy⟩
    have act : Runs W body y k F (fun x => Cursor i (j+1) x ∧ K (i+1) x) := by
      apply (round ⟨i, hi⟩ y cy.index score hy).mono sub' le_rfl
      exact fun x g hx => ⟨cy.frame keep g, hx⟩
    apply act.seq_same
    rintro x fx ⟨cx, hx⟩
    apply (advance_run s eq cx).mono sub le_rfl
    exact fun r g cr => ⟨i+1, by omega, cr, ((f.trans fy).trans fx).trans (g.mono sub),
      stable _ _ _ g hx⟩

#print axioms scan
#print axioms scan_run

end CVPRelease.WeighAll
