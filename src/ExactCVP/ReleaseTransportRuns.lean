import ExactCVP.ReleaseTransportScratch
import ExactCVP.ReleaseTransportCost

/-! # Composition and the memory-to-memory transport contract -/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Memory State bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)

variable {n L w base src dst : ℕ} {U : Tiny.Change n} {z y : Coeff n}
  {m u : Memory} {t : State}

/-- Flat signed words in the library's canonical row-major order. -/
theorem Entry.of_words (rank : m 240 = (n : ℤ)) (wire : m 242 = (L : ℤ))
    (mat : m 245 = (base : ℤ)) (vec : m 202 = (src : ℤ)) (dest : m 204 = (dst : ℤ))
    (hn : n ≤ L) (hb : 258 ≤ base) (hs : 258 ≤ src)
    (he : base+n*n ≤ dst) (hv : src+n ≤ dst)
    (data : WordsAt m base (zm U)) (candidate : WordsAt m src (List.ofFn z))
    (hu : Edge.FitsTable w U) (hz : Edge.Fits w z) : Entry L w base src dst U z m :=
  ⟨rank, wire, mat, vec, dest, hn, hb, hs, he, hv,
    Edge.tableAt_iff_words.mpr data, Edge.rowAt_iff_words.mpr candidate, hu, hz⟩

/-- One may also read both mathematical inputs directly from entry memory. -/
theorem Entry.of_memory (rank : m 240 = (n : ℤ)) (wire : m 242 = (L : ℤ))
    (mat : m 245 = (base : ℤ)) (vec : m 202 = (src : ℤ)) (dest : m 204 = (dst : ℤ))
    (hn : n ≤ L) (hb : 258 ≤ base) (hs : 258 ≤ src)
    (he : base+n*n ≤ dst) (hv : src+n ≤ dst)
    (hu : Edge.RegionFits m base (n*n) w) (hz : Edge.RegionFits m src n w) :
    Entry L w base src dst (Matrix.of (Edge.tableView m base n n)) (Edge.rowView m src n) m :=
  ⟨rank, wire, mat, vec, dest, hn, hb, hs, he, hv,
    fun _ _ => rfl, fun _ => rfl, hu.rows, fun i => hz _ i.isLt⟩

theorem writes_card (high : 258 ≤ dst) (n : ℕ) : (writes dst n).card = n + 21 := by
  let low := setupWrites ∪ (MatVec.scratch ∪ suffixWrites)
  have split : writes dst n = low ∪ rg dst n := by
    ext i
    simp only [writes, MatVec.writes, low, Finset.mem_union]
    tauto
  have sep : Disjoint low (rg dst n) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [low, setupWrites, suffixWrites, MatVec.mem_scratch,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_rg] at hj
    omega
  rw [split, Finset.card_union_of_disjoint sep, show low.card = 21 by decide]
  simp [rg, Nat.add_comm]

/-- No writes to any high words outside the output interval, including
the whole gap up to and beyond the computed public pointer. -/
theorem high_frame (fr : SameOutside (writes dst n) m u) {i : ℕ} (hi : 257 ≤ i)
    (off : i < dst ∨ dst+n ≤ i) : u i = m i :=
  fr i (by rw [mem_writes]; omega)

/-- Indirect reads and writes in chronological order. The direct code
adds six empty observations before the image and seventeen after it. -/
def schedule (base src dst : ℕ) (U : Tiny.Change n) (z : Coeff n) : Edge.Log :=
  List.replicate 6 none ++ (MatVec.schedule base src dst 1 U z ++ List.replicate 17 none)

theorem schedule_length (base src dst : ℕ) (U : Tiny.Change n) (z : Coeff n) :
    (schedule base src dst U z).length = ticks n := by
  rw [schedule, List.length_append, List.length_append, MatVec.schedule_length,
    List.length_replicate, List.length_replicate, ticks]

/-- Exact count and the physical frame are established before choosing a host. -/
theorem trace (h : Entry L w base src dst U z m) :
    ∃ u, Edge.ExactRun (window L w dst n) text m u (ticks n) (writes dst n) ∧
      Output L dst (Tiny.push U z) u ∧ Edge.Observed text m (schedule base src dst U z) := by
  obtain ⟨a, setup, args, input⟩ := setup_exact h
  obtain ⟨b, mul, copied, reads⟩ := image_exact h setup args input
  obtain ⟨c, finish, out, suffixObs⟩ := suffix_exact h.high copied w
  have first := setup.enlarge (show setupWrites ⊆ writes dst n from Finset.subset_union_left)
  have middle : MatVec.writes dst n ⊆ writes dst n :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have last : suffixWrites ⊆ writes dst n :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have headObs : Edge.Observed (block setupOps) m (List.replicate 6 none) :=
    Edge.Observed.ops _ (by simp [setupOps, Named.Op.lower]) rfl
  exact ⟨c, first.seq ((mul.enlarge middle).seq (finish.enlarge last)), out,
    headObs.seq setup rfl (reads.seq mul (MatVec.schedule_length ..) suffixObs)⟩

theorem exact_run (h : Entry L w base src dst U z m) :
    ∃ u, Edge.ExactRun (window L w dst n) text m u (ticks n) (writes dst n) ∧
      Output L dst (Tiny.push U z) u := by
  obtain ⟨u, path, out, _⟩ := trace h
  exact ⟨u, path, out⟩

/-- Library contract for use as a component of a larger returning text. -/
theorem runs (h : Entry L w base src dst U z m) :
    Runs (window L w dst n) text m (ticks n) (writes dst n) (Output L dst (Tiny.push U z)) := by
  obtain ⟨_, path, out⟩ := exact_run h
  exact path.runs out

theorem prefixIn (h : Entry L w base src dst U z m) :
    PrefixIn text m (ticks n) (writes dst n) := by
  obtain ⟨_, path, _⟩ := exact_run h
  exact path.writes

theorem Output.words (out : Output L dst y u) : WordsAt u dst (List.ofFn y) :=
  Edge.rowAt_iff_words.mp out.image

theorem output_width (h : Entry L w base src dst U z m) (out : Output L dst (Tiny.push U z) u)
    (i : Fin n) : bits (u (dst+i.val)) ≤ 2*w + n.size := by
  rw [out.image i, Tiny.push_eq]
  exact MatVec.image_bits h.payload.matrixBits h.payload.vectorBits i

/-- The final matrix result is precisely the vector seen at the public handoff.
No support or success hypothesis is involved in constructing this row. -/
theorem Output.row (out : Output L dst y t.mem) (high : 258 ≤ dst) (hn : n ≤ L)
    (live : t.halted = false) (k : ℕ) :
    ExitFields.Row L (fieldBound L dst.size) ⟨y, t, k⟩ :=
  ⟨live, dst, pointer L dst n, high, (pointer_room L dst n).1, (pointer_room L dst n).2,
    pointer_size hn dst, out.flag, out.vector, out.rank, out.scratch, out.image⟩

#print axioms Entry.of_words
#print axioms Entry.of_memory
#print axioms writes_card
#print axioms trace
#print axioms exact_run
#print axioms runs
#print axioms prefixIn
#print axioms high_frame
#print axioms schedule_length
#print axioms output_width
#print axioms Output.row

end CVPRelease.Transport
