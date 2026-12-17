import ExactCVP.ReleaseBasisGridAdapters

/-! # Composition with the 104-instruction resident grid generator -/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

variable {b d z : Memory} {log : Edge.Log}

theorem grid_keep (lay : Layout L m n a) (fr : SameOutside (gridWrites a m n g) s u)
    (i : ℕ) (where_ : i = 204 ∨ 230 ≤ i ∧ i ≤ 235 ∨ 240 ≤ i ∧ i ≤ 255 ∨
      257 ≤ i ∧ i < gridBase a m n ∨ frontier a m n g ≤ i) : u i = s i := by
  have := grid_high lay
  unfold frontier gridBase at where_
  unfold gridBase at this
  apply fr
  simp only [gridWrites, GridRAM.residentWrites, GridRAM.descriptorWrites, outRegs,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, GridRAM.mem_writes]
  omega

theorem grid_preserved (lay : Layout L m n a)
    (fr : SameOutside (gridWrites a m n g) s u) : Preserved a s u := by
  have := rowBase_eq a m n
  have := rows_end a m n
  have := unit_start a m n
  have := unit_end a m n
  have := gridBase_eq a m n
  exact ⟨fun i lo hi => grid_keep lay fr i (by omega),
    fun i lo hi => grid_keep lay fr i (by omega)⟩

theorem query_kept (lay : Layout L m n a) (fr : SameOutside (gridWrites a m n g) s u)
    (h : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n) D (rows X) 1 s) :
    QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n) D (rows X) 1 u := by
  have keep := grid_keep lay fr
  have := row_high lay
  have := rows_end a m n
  have := unit_start a m n
  have := unit_end a m n
  have := gridBase_eq a m n
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> rw [keep _ (by omega)]
    all_goals first
      | exact h.args.rows | exact h.args.cols | exact h.args.left
      | exact h.args.right | exact h.args.dest | exact h.args.denom
  · intro i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega)).trans (h.left i j)
  · intro i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega)).trans (h.right i j)

/-- Intermediate memories of the exact grid path. The observer includes
both dimension reads, the descending scan and the ordered high stores. -/
structure GridPath (a : Bases) (A : Basis m n) (w : ℕ) (u b d z : Memory)
    (log : Edge.Log) : Prop where
  handoff : ExactRun (window a m n w) (block handoffOps) u b 1 {209}
  pointer : b 209 = (fieldBase a m n : ℤ)
  data : WordsAt b (fieldBase a m n) (Spec.basisFields A)
  resident : ExactRun (window a m n w) GridRAM.residentText b d log.length
    (GridRAM.residentWrites m n (Grid.entryBits A) (fieldBase a m n))
  duration : log.length ≤ 8 + GridRAM.ticks m n (Grid.entryBits A)
  observed : Edge.Observed GridRAM.residentText b log
  order : log.filterMap id = GridRAM.residentSchedule A (fieldBase a m n)
  grid : GridRAM.Result A (fieldBase a m n + 2) (gridBase a m n) d
  source : WordsAt d (fieldBase a m n) (Spec.basisFields A)
  base : d 209 = (fieldBase a m n : ℤ)
  publish : ExactRun (window a m n w) (block publishOps) d z 4 outRegs
  profile : Profile a m n (Grid.entryBits A) z

theorem GridPath.path (h : GridPath a A w u b d z log) :
    ExactRun (window a m n w) gridText u z (1 + (log.length + 4))
      (gridWrites a m n (Grid.entryBits A)) :=
  join h.handoff (join h.resident h.publish)

theorem grid_path (lay : Layout L m n a) (hg : Grid.entryBits A ≤ w)
    (f : Fields c L a X y D A w s u) :
    ∃ b d z log, GridPath a A w u b d z log := by
  obtain ⟨b, first, ptr, data⟩ := handoff_exact lay f
  obtain ⟨d, log, middle, bound, ⟨out, src, base⟩, obs, order⟩ :=
    GridRAM.resident_traffic (field_high lay) ptr data
  have zero : d 255 = 0 := by
    have hi := grid_high lay
    unfold gridBase at hi
    refine (middle.frame 255 ?_).trans ((first.frame 255 (by decide)).trans f.header.zero)
    simp only [GridRAM.residentWrites, GridRAM.descriptorWrites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, GridRAM.mem_writes]
    omega
  obtain ⟨z, last, profile⟩ := publish_exact lay hg zero out
  have fit := resident_fits a m n hg
  exact ⟨b, d, z, log, first, ptr, data, enlarge_window middle fit.1 fit.2, bound,
    obs, order, out, src, base, last, profile⟩

/-- All the resident arrays and descriptors in one memory. Slot 204 and
the published base 236 both point immediately past the canonical fields.
The free pointer 239 is the *actual* cursor, including the terminal pair. -/
structure Result (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (w : ℕ) (s z : Memory) : Prop extends Original c L a X y D s z where
  input : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n) D (rows X) 1 z
  canonical : QueryRAM.Output (fieldBase a m n) w A z
  pointer : z 209 = (fieldBase a m n : ℤ)
  endFields : z 204 = (gridBase a m n : ℤ)
  grid : GridRAM.Result A (fieldBase a m n + 2) (gridBase a m n) z
  profile : Profile a m n (Grid.entryBits A) z
  clean : Guest.Clean (frontier a m n (Grid.entryBits A)) z

theorem GridPath.result (path : GridPath a A w u b d z log) (lay : Layout L m n a)
    (f : Fields c L a X y D A w s u) : Result c L a X y D A w s z := by
  have fr := path.path.frame
  have last := path.publish.frame
  have keep := grid_keep lay fr
  exact ⟨f.toOriginal.keep lay (grid_preserved lay fr), query_kept lay fr f.input,
    QueryRAM.Output.ofWords (publish_words last (field_high lay) path.source) f.canonical.fits,
    (publish_keep last _ (by decide)).trans path.base, (keep _ (.inl rfl)).trans f.next,
    published_grid lay last path.grid, path.profile, fun i top =>
      (keep _ (by omega)).trans (f.clean i ((Nat.le_add_right ..).trans top))⟩

/-- Composable suffix for the actual query return. -/
theorem grid_runs (lay : Layout L m n a) (hg : Grid.entryBits A ≤ w)
    (f : Fields c L a X y D A w s u) :
    Runs (window a m n w) gridText u (gridTicks m n (Grid.entryBits A))
      (gridWrites a m n (Grid.entryBits A)) (Result c L a X y D A w s) := by
  obtain ⟨_, _, z, log, path⟩ := grid_path lay hg f
  exact ⟨z, _, path.path.steps, Nat.add_le_add_left (Nat.add_le_add_right path.duration 4) 1,
    path.result lay f, path.path.frame, path.path.writes⟩

/-- The measured width appears only in the proof of the actual write
interval and in this sharper fuel bound. -/
theorem measured_runs (h : Start c L a X y D A t w s) :
    Runs (window a m n w) text s (fieldTicks m n w + gridTicks m n (Grid.entryBits A))
      (writes a m n (Grid.entryBits A)) (Result c L a X y D A w s) :=
  (field_runs h).seq fun _ _ f => grid_runs h.layout h.bound f

theorem runs (h : Start c L a X y D A t w s) :
    Runs (window a m n w) text s (ticks m n w) (writes a m n (Grid.entryBits A))
      (Result c L a X y D A w s) := by
  apply (measured_runs h).mono (Finset.Subset.refl _) _ (fun _ _ out => out)
  have := GridRAM.ticks_mono (m := m) (n := n) h.bound
  unfold ticks gridTicks
  omega

#print axioms grid_keep
#print axioms grid_preserved
#print axioms query_kept
#print axioms grid_path
#print axioms GridPath.path
#print axioms GridPath.result
#print axioms grid_runs
#print axioms measured_runs
#print axioms runs

end CVPRelease.BasisGrid
