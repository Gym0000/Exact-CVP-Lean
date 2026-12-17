import ExactCVP.ReleaseWeightFrameJoined

/-! # The paid saves, exports and empty return -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

/-- No inputs are borrowed from scratch, even for the initial zero. -/
theorem save_exact (room : 256 < W.hi) (hl : l ≤ W.hi) (hk : k ≤ l)
    (hn : n.size ≤ W.width) (rank : v 216 = ↑l) (orig : v 245 = ↑n) (cut : v 217 = ↑k) :
    ∃ u, ExactRun W (block saveOps) v u 4 saveWrites ∧ Saved l n k u := by
  have wl : addressBits l ≤ (W.env 0).width := address_word hl
  have wk : addressBits k ≤ (W.env 0).width := address_word (hk.trans hl)
  have wn : addressBits n ≤ (W.env 0).width := hn.trans (ColumnRAM.env_width W)
  have safe : safeBlock W saveOps v := by
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, rank, orig, cut, wl, wk, wn]
    omega
  have wr : writesIn saveWrites saveOps v := by
    simp [saveOps, saveWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock saveOps safe wr, ⟨?_,?_,?_,?_⟩⟩
  all_goals simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank, orig, cut]

theorem input_after (layout : Layout a c f m l k xs.length)
    (h : Input a c f X y D k xs n v) (fr : SameOutside saveWrites v u) :
    Input a c f X y D k xs n u ∧ variance u = variance v ∧ rawBits u = rawBits v := by
  have ha := layout.colsHigh
  have hc := layout.childHigh
  have high (i : ℕ) (hi : 256 < i) : u i = v i :=
    fr _ (by simp only [saveWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨⟨⟨⟨(fr 210 (by decide)).trans h.cut.dim, (fr 211 (by decide)).trans h.cut.pivot,
    (fr 212 (by decide)).trans h.cut.original, (fr 216 (by decide)).trans h.cut.count, ?_⟩,
    (fr 217 (by decide)).trans h.cut.visits⟩, (fr 243 (by decide)).trans h.den,
    (fr 244 (by decide)).trans h.origin, (fr 233 (by decide)).trans h.count,
    (fr 245 (by decide)).trans h.rank, ?_⟩, ?_, ?_⟩
  · exact fun j hj i => (high _ (by omega)).trans (h.cut.xs j hj i)
  · exact fun i j => (high _ (by omega)).trans (h.children i j)
  · rw [variance, variance, fr 56 (by decide), fr 57 (by decide)]
  · rw [rawBits, rawBits, fr 56 (by decide), fr 57 (by decide)]

theorem Saved.keep {endp : ℕ} (s : Saved l n k v) (hf : 257 < f)
    (fr : SameOutside (scratch f endp) v u) : Saved l n k u :=
  ⟨(fr 150 (by rw [mem_scratch]; omega)).trans s.zero,
   (fr 153 (by rw [mem_scratch]; omega)).trans s.rank,
   (fr 154 (by rw [mem_scratch]; omega)).trans s.original,
   (fr 156 (by rw [mem_scratch]; omega)).trans s.cut⟩

/-- A standalone four-instruction suffix at the builder return. -/
theorem publish_exact (room : 256 < W.hi) (ne : 0 < N)
    (top : limit (next f m l k N) N ≤ W.hi) (s : Saved l n k v)
    (count : v 221 = ↑N) (sum : v 223 = ↑(sums (next f m l k N) N))
    (table : v 224 = ↑(rowBase (base f m l) m (l-k))) :
    ∃ u, ExactRun W (block publishOps) v u 4 portWrites ∧ Ports f m l k N n u := by
  have wc : addressBits N ≤ (W.env 0).width := address_word (by unfold limit at top; omega)
  have ws : addressBits (sums (next f m l k N) N) ≤ (W.env 0).width :=
    address_word (i := sums (next f m l k N) N) (by unfold limit at top; omega)
  have wr : addressBits (rowBase (base f m l) m (l-k)) ≤ (W.env 0).width :=
    address_word (i := rowBase (base f m l) m (l-k)) (by
      unfold limit sums WeightJoin.weights WeightJoin.pairs next scoreBase at top
      omega)
  have safe : safeBlock W publishOps v := by
    simp [publishOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, s.zero, count, sum, table, wc, ws, wr]
    omega
  have dest : writesIn portWrites publishOps v := by
    simp [publishOps, portWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock publishOps safe dest, ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp [publishOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    s.zero, s.rank, s.original, s.cut, sum, count, table, records, sumBase, ne.ne',
    frontier_pos ne, limit]

/-- No load, allocation or variance test occurs on this arm. -/
theorem empty_exact (m : ℕ) (room : 256 < W.hi) (hf : f ≤ W.hi)
    (s : Saved l n k v) (ptr : v 211 = ↑f) :
    ∃ u, ExactRun W (block emptyOps) v u 3 portWrites ∧ Ports f m l k 0 n u := by
  have wf : addressBits f ≤ (W.env 0).width := address_word hf
  have safe : safeBlock W emptyOps v := by
    simp [emptyOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, s.zero, ptr, wf]
    omega
  have wr : writesIn portWrites emptyOps v := by
    simp [emptyOps, portWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock emptyOps safe wr, ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp [emptyOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, s.zero,
    s.rank, s.original, s.cut, ptr, records, sumBase, frontier, allocation]

theorem Ports.control (p : Ports f m l k N n v) : Ports f m l k N n (v.update ctl 1) := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, p.count, p.cumulative,
    p.table, p.rank, p.original, p.cut, p.free]

#print axioms save_exact
#print axioms input_after
#print axioms publish_exact
#print axioms empty_exact

end CVPRelease.WeightFrame
