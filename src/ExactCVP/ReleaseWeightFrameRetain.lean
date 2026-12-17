import ExactCVP.ReleaseWeightFrameBlocks

/-! # The builder certificate after publication

All premises about scores, minima and cumulative sums are obtained from
the builder. In particular the original prefix entry witness still works
in the final memory, where both its cursor and saved accumulator agree.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open WeightJoin (pairs weights targetBase)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

private theorem above (fr : SameOutside portWrites v u) (i : ℕ) (hi : 152 < i) :
    u i = v i := fr _ (by simp only [portWrites, Finset.mem_insert, Finset.mem_singleton]; omega)

private theorem prefix_keep {p q : ℕ} {start : Memory} {ws : List ℕ}
    (hp : 152 < p) (hq : 152 < q) (fr : SameOutside portWrites v u)
    (h : Prefix.PrefixResult start p q ws v) : Prefix.PrefixResult start p q ws u :=
  ⟨⟨(fr 200 (by decide)).trans h.desc.src, (fr 201 (by decide)).trans h.desc.dst,
     (fr 202 (by decide)).trans h.desc.count⟩,
   fun i => (above fr _ (by omega)).trans (h.source i),
   fun i => (above fr _ (by omega)).trans (h.output i),
   (fr 25 (by decide)).trans h.total, (fr 26 (by decide)).trans h.saved,
   ⟨(fr 20 (by decide)).trans h.done.left, (fr 21 (by decide)).trans h.done.index,
    (fr 22 (by decide)).trans h.done.one⟩⟩

theorem full_keep {o b : ℕ} {ne : 0 < N} {V : Fin N → WeighAll.Fraction}
    {q : WeighAll.Fraction} (ho : 152 < o) (fr : SameOutside portWrites v u)
    (h : WeighAll.FullResult (pairs o N) (weights o N) (sums o N) b V ne q v) :
    WeighAll.FullResult (pairs o N) (weights o N) (sums o N) b V ne q u := by
  have hp : 152 < pairs o N := ho.trans_le (Nat.le_add_right ..)
  have hw : 152 < weights o N := hp.trans_le (Nat.le_add_right ..)
  have hs : 152 < sums o N := hw.trans_le (Nat.le_add_right ..)
  obtain ⟨j,best,least⟩ := h.table.best
  obtain ⟨start,pref⟩ := h.sums
  have src := h.table.inputs
  exact ⟨⟨⟨⟨(fr 220 (by decide)).trans src.base,(fr 221 (by decide)).trans src.count,
      fun i => (above fr _ (by omega)).trans (src.num i),
      fun i => (above fr _ (by omega)).trans (src.den i)⟩,
      src.toParams.frame fr (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨j,⟨(fr 215 (by decide)).trans best.num,(fr 216 (by decide)).trans best.den⟩,least⟩,
      fun i => (above fr _ (by omega)).trans (h.table.cell i)⟩,
    (fr 223 (by decide)).trans h.address,(fr 25 (by decide)).trans h.total,
    start,prefix_keep hw hs fr pref⟩

theorem built_keep {ne : 0 < xs.length} (hf : 257 < f)
    (h : Built f X y D k xs ne Q n v) (fr : SameOutside portWrites v u) :
    Built f X y D k xs ne Q n u := by
  have hp : 258 ≤ base f m l := WindowTable.base_high hf
  have ht : 258 ≤ targetBase (base f m l) m (l-k) := hp.trans (Nat.le_add_right ..)
  have hr : 258 ≤ rowBase (base f m l) m (l-k) := ht.trans (Nat.le_add_right ..)
  have ho : 258 ≤ next f m l k xs.length := hr.trans (Nat.le_add_right ..)
  have hd := h.entry.header
  refine ⟨h.positive,⟨⟨(fr 230 (by decide)).trans hd.rows,(fr 231 (by decide)).trans hd.stride,
    (fr 232 (by decide)).trans hd.base,(fr 233 (by decide)).trans hd.count,
    (fr 234 (by decide)).trans hd.scale,(fr 235 (by decide)).trans hd.precision,
    (fr 217 (by decide)).trans hd.num,(fr 218 (by decide)).trans hd.den⟩,?_,?_,?_⟩,
    (fr 224 (by decide)).trans h.rowPtr,?_,full_keep (o := next f m l k xs.length)
      (by omega) fr h.built⟩
  · exact fun i j => (above fr _ (by omega)).trans (h.entry.matrix i j)
  · exact fun i => (above fr _ (by omega)).trans (h.entry.target i)
  · exact fun i j => (above fr _ (by omega)).trans (h.entry.children i j)
  · unfold next at ho
    exact fun i => (above fr _ (by omega)).trans (h.raw i)

/-- The positive clause becomes available precisely when a reader exists. -/
structure Result (f : ℕ) (X : Data m l) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (l-k))) (Q : ℚ) (n : ℕ) (u : Memory) : Prop where
  ports : Ports f m l k xs.length n u
  built : ∀ ne : 0 < xs.length, Built f X y D k xs ne Q n u

/-- A composable suffix starting in exactly the memory returned by WindowTable.joined. -/
theorem after_join {ne : 0 < xs.length} (hf : 257 < f)
    (top : limit (next f m l k xs.length) xs.length ≤ W.hi)
    (s : Saved l n k v) (h : Built f X y D k xs ne Q n v) :
    ∃ u, Edge.ExactRun W (block publishOps) v u 4 portWrites ∧ Result f X y D k xs Q n u := by
  have room : 256 < W.hi := by
    rw [← frontier_pos ne, frontier] at top
    omega
  obtain ⟨u,path,p⟩ := publish_exact room ne top s h.built.table.inputs.count
    h.built.address h.rowPtr
  exact ⟨u,path,p,fun _ => built_keep hf h path.frame⟩

#print axioms full_keep
#print axioms built_keep
#print axioms after_join

end CVPRelease.WeightFrame
