import ExactCVP.ReleaseGridFilterScan

/-! # The returning fragment and its reusable input ports -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

/-- The output descriptor is base 119, count 115 and frontier 212.
The original rank, cache, table, table length and depth are reusable. -/
structure Result (a : ℕ) (C : Cache n) (A : Basis m n) (p b d : ℕ) (qs : List Width)
    (u : Memory) : Prop where
  src : Source a C p qs u
  ports : Ports p qs.length d u
  start : u 119 = (b : ℤ)
  count : u 115 = ((accepted A d qs).length : ℤ)
  frontier : u 212 = ((b+2*(accepted A d qs).length : ℕ) : ℤ)
  table : WordsAt u b (pack (accepted A d qs))
  exhausted : u 113 = 0
  endGrid : u 112 = ((p+2*qs.length : ℕ) : ℤ)

theorem Result.next (h : Result a C A p b d qs u) :
    Input a C p (b+2*(accepted A d qs).length) d qs u :=
  ⟨h.src, h.ports, h.frontier⟩

/-- Read exactly as many pairs as the physical count, starting at the
returned base. This form works for a list with duplicates. -/
def readback (u : Memory) : List ℚ :=
  (List.range (u 115).toNat).map (pairValue u (u 119).toNat)

theorem Result.decode (h : Result a C A p b d qs u) :
    readback u = (qs.map GridSolve.decode).filter (GridSolve.allowed A d) := by
  rw [readback, h.count, h.start, Int.toNat_natCast, Int.toNat_natCast, read_pack h.table, ordered]

theorem Result.positions (h : Result a C A p b d (GridRAM.output A) u) :
    readback u = GridSolve.positions A d := h.decode

theorem Result.length (h : Result a C A p b d qs u) :
    (readback u).length = (accepted A d qs).length := by
  rw [readback, List.length_map, List.length_range, h.count, Int.toNat_natCast]

theorem exact_run (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Room W a (cache D X y) p b 0 d qs) (pos : Positive qs)
    (h : Input a (cache D X y) p b d qs u) :
    Exact W text u (fuel A d qs) (writes b (accepted A d qs).length)
      (Result a (cache D X y) A p b d qs) := by
  let K := (accepted A d qs).length
  have sub : changes b K ⊆ writes b K := Finset.subset_insert _ _
  have first : writes b 0 ⊆ writes b K :=
    Finset.insert_subset_insert 119 (changes_inside le_rfl (by omega))
  have last : ({212} : Finset ℕ) ⊆ writes b K := by
    simp [mem_writes, mem_scratch]
  apply (init_exact l h).seq (j := elapsed A d qs + 3 + 1) first (Finset.Subset.refl _)
  rintro v f ⟨cur, old⟩
  apply (scan_exact rep full hn l pos (h.src.frame l.lay f) cur).seq (j := 1) sub last
  intro w g done
  have hb := l.lay.high
  have cap : b+2*K ≤ W.hi := by
    have : K ≤ qs.length := length_le ..
    have := l.capacity
    omega
  obtain ⟨x, ret, fr, fix, pre⟩ := finish_exact l.top cap done.cursor
  have frame := ((f.mono first).trans (g.mono sub)).trans (fix.mono last)
  have base : w 119 = (b : ℤ) := by
    apply Eq.trans (g 119 _) old
    rw [mem_changes]
    rintro (h₁|h₁)
    · exact (scratch_bound h₁).2.2.2.2.1 rfl
    · omega
  refine ⟨x, ret, ⟨h.src.frame l.lay frame, h.ports.frame hb frame,
    (fix _ (by decide)).trans base, (fix _ (by decide)).trans ?_, fr,
    wordsAt_frame done.table fix ?_, (fix _ (by decide)).trans ?_,
    (fix _ (by decide)).trans done.cursor.ptr⟩, fix, pre⟩
  · simpa only [Nat.zero_add] using done.cursor.count
  · apply Finset.disjoint_left.mpr
    intro i hi mem
    rw [mem_rg] at mem
    rw [Finset.mem_singleton] at hi
    omega
  · simpa only [Nat.cast_zero] using done.cursor.left

theorem runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (h : Input a (cache D X y) p b d qs u) :
    Runs (window a b d (cache D X y) qs) text u (ticks n qs.length)
      (writes b (accepted A d qs).length) (Result a (cache D X y) A p b d qs) :=
  (exact_run rep full hn (tight l _ _) pos h).runs.mono (Finset.Subset.refl _)
    (fuel_le ..) (fun _ _ out => out)

#print axioms readback
#print axioms Result.positions
#print axioms exact_run
#print axioms runs

end CVPRelease.GridFilter
