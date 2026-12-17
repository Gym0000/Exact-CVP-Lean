import ExactCVP.ReleaseBasisGridRead

/-! # Frames for every execution prefix -/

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

variable {i : ℕ}

/-- The only temporary exceptions in the flag are the cut and remaining count.
In high memory the old allocation, two skipped gaps and the clean tail are
all protected. The upper limit uses the observed grid size. -/
def Protected (a : Bases) (m n g i : ℕ) : Prop :=
  240 ≤ i ∧ i ≤ 255 ∧ i ≠ 247 ∧ i ≠ 248 ∨
  257 ≤ i ∧ i < a.free ∨ afterRows a m n ≤ i ∧ i < unitBase a m n ∨
  unitBase a m n + n*n ≤ i ∧ i < fieldBase a m n ∨ frontier a m n g ≤ i

theorem outside (lay : Layout L m n a) (hn : 0 < n) (hp : Protected a m n g i) :
    i ∉ writes a m n g := by
  have free := ProjectRows.free_high lay
  have pos := row_high lay
  have lo := rowBase_eq a m n
  have ar := rows_end a m n
  have cut : a.free + (n+1)*m ≤ afterRows a m n := ProjectRows.cut_end a m hn
  have unit := unit_start a m n
  have field := unit_end a m n
  have grid := gridBase_eq a m n
  unfold Protected frontier at hp
  simp only [writes, fieldWrites, Finset.mem_union, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [rowWrites, indexRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      ProjectRows.mem_writes, ← show rowBase a m n = ProjectRows.q a m n 0 from rfl,
      ← show afterRows a m n = ProjectRows.frontier a m n 0 from rfl]
    omega
  · simp only [normalizeWrites, Finset.mem_union, BatchSetup.mem_prepare,
      BatchSetup.beginWrites, BatchSetup.linkWrites, Finset.mem_insert, Finset.mem_singleton,
      QueryRAM.mem_writes, ← show unitBase a m n = BatchSetup.a (afterRows a m n) m n n from rfl]
    omega
  · simp only [gridWrites, GridRAM.residentWrites, GridRAM.descriptorWrites, outRegs,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, GridRAM.mem_writes,
      ← show gridBase a m n = GridRAM.dest m n (fieldBase a m n) from rfl]
    omega

/-- This contract applies to actual intermediate states, including times
when the temporary index is zero. -/
structure PrefixFrame (a : Bases) (m n g : ℕ) (s u : Memory) : Prop where
  same : SameOutside (writes a m n g) s u
  keep : ∀ i, Protected a m n g i → u i = s i
  high : ∀ i, 257 ≤ i → i < a.free → u i = s i
  clean : Guest.Clean (frontier a m n g) u

theorem prefix_frame (h : Start c L a X y D A t w s)
    (fr : SameOutside (writes a m n g) s u) : PrefixFrame a m n g s u := by
  have keep : ∀ i, Protected a m n g i → u i = s i :=
    fun i hp => fr _ (outside h.layout h.pos hp)
  have bound : a.free ≤ frontier a m n g := by
    have := rowBase_eq a m n
    have := rows_end a m n
    have := after_le a m n g
    omega
  exact ⟨fr, keep, fun i lo hi => keep i (.inr (.inl ⟨lo,hi⟩)),
    fun i top => (keep i (by unfold Protected; omega)).trans (h.clean i (bound.trans top))⟩

theorem PrefixFrame.packed (p : PrefixFrame a m n g s u) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) : GramRAM.Packed u a.cols X y :=
  packed_of_high lay data p.high

theorem PrefixFrame.change (p : PrefixFrame a m n g s u) (lay : Layout L m n a)
    (U : Tiny.Change n) (old : Edge.TableAt s a.change U) : Edge.TableAt u a.change U := by
  intro i j
  have := Edge.flat_bound i j
  have := lay.changeHigh
  have := lay.transformation
  exact (p.high _ (by omega) (by omega)).trans (old i j)

theorem PrefixFrame.words (p : PrefixFrame a m n g s u) {d : ℕ} {xs : List ℤ}
    (lo : 257 ≤ d) (hi : d + xs.length ≤ a.free) (old : WordsAt s d xs) : WordsAt u d xs :=
  fun i => (p.high _ (by omega) (by omega)).trans (old i)

/-- Restoring both temporary registers yields the stronger final equality. -/
theorem final_frame
    (fr : SameOutside (writes a m n g) s u) (out : Result c L a X y D A w s u) :
    SameOutside (writes a m n g \ indexRegs) s u := by
  intro i hi
  by_cases changed : i ∈ indexRegs
  · simp only [indexRegs, Finset.mem_insert, Finset.mem_singleton] at changed
    exact out.preserved.registers i (by omega) (by omega)
  · exact fr i (fun mem => hi (Finset.mem_sdiff.mpr ⟨mem, changed⟩))

#print axioms outside
#print axioms prefix_frame
#print axioms PrefixFrame.change
#print axioms PrefixFrame.packed
#print axioms PrefixFrame.words
#print axioms final_frame

end CVPRelease.BasisGrid
