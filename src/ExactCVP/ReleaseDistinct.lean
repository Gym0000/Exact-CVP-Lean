import ExactCVP.ReleaseRadix
import ExactCVP.ReleaseDistinctScan

/-!
# Stable radix sort followed by distinct-key enumeration

Use the sort's descriptor in registers 200, 201, 202, 203 and 206 and set
204 to an output range of capacity u. The count returns in 22. The sort
rewrites the original ID array in place. The scan leaves that sorted array
available alongside the new array of first representatives.

The standalone entry is `scan_run`. The bridge `scan_sorted_run` accepts
`Radix.SortedIDs` directly. The combined entry `sortDistinct_run` requires
only the original ID array and keys, with arbitrary prior scratch contents.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Distinct

variable {w : Window} {u src ids out b : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs : List (Fin u)}

/-- Additional placement facts for the output, independent of its contents. -/
structure Fresh (w : Window) (src ids out u : ℕ) : Prop where
  high : 256 < out
  bound : out + u ≤ w.hi
  keys : apart src u out u
  array : apart ids u out u

theorem Fresh.layout (fresh : Fresh w src ids out u) (lay : Radix.Layout w src ids u b b)
    (bound : ∀ i, f i < 2^b) : Layout w src ids out f :=
  ⟨⟨lay.sourceHigh, lay.sourceEnd, fresh.keys⟩,
   ⟨lay.destHigh, lay.destEnd, fresh.array⟩, fresh.high, fresh.bound, (lay.fits bound).keys⟩

/-- The exact result, as a function of the unsorted list. -/
def distinctIDs (f : Fin u → ℕ) (xs : List (Fin u)) (b : ℕ) :=
  representatives f (Radix.passes f xs b)

structure Result (before : Memory) (src ids out b : ℕ) (f : Fin u → ℕ)
    (xs : List (Fin u)) (s : Memory) : Prop where
  sorted : Radix.SortedIDs src ids b f xs s
  dest : s 204 = (out : ℤ)
  output : Output before out f xs (distinctIDs f xs b) s

/-- The linear pass uses the same pointers, table, and sorted ID array that
the sort returns. The final place and bit counter also survive the pass. -/
theorem scan_sorted_run (lay : Layout w src ids out f) (len : xs.length = u)
    (sorted : Radix.SortedIDs src ids b f xs m) (ptr : m 204 = (out : ℤ)) :
    Runs w scan m (23*u+9) (scanWrites out u) (Result m src ids out b f xs) := by
  have a := sorted.saved.args
  have args : Args m src ids out u := ⟨a.source, a.dest, a.rows, ptr⟩
  have run := scan_run lay args sorted.saved.keys (sorted.perm.length_eq.trans len)
    sorted.output sorted.ordered
  apply run.result
  intro v fr hv
  have high := lay.high
  have place := (fr 203 (by rw [mem_scanWrites]; omega)).trans a.place
  have done := (fr 206 (by rw [mem_scanWrites]; omega)).trans sorted.done
  have r := hv.saved.args
  exact ⟨⟨⟨⟨r.source, r.stream, r.rows, place⟩, hv.saved.keys⟩, done, hv.saved.words,
    sorted.perm, sorted.ordered, sorted.stable⟩, r.dest,
    hv.output.words, hv.output.count, hv.output.bound, sorted_spec sorted.ordered,
    hv.output.untouched⟩

/-- The two fixed programs share the ID range in register 201. -/
def sortDistinct : Text := .seq Radix.sortIDs scan

theorem sortDistinct_clean : coinFree (lowered sortDistinct) = true :=
  coinFree_seq Radix.sortIDs_clean scan_clean

def sortDistinctWrites (ids out u : ℕ) := Radix.sortWrites ids u ∪ scanWrites out u

theorem mem_sortDistinctWrites {a : ℕ} : a ∈ sortDistinctWrites ids out u ↔
    (20 ≤ a ∧ a < 30) ∨ a = 203 ∨ a = 205 ∨ a = 206 ∨ a = 256 ∨
    (ids ≤ a ∧ a < ids + u) ∨ (out ≤ a ∧ a < out + u) := by
  simp only [sortDistinctWrites, Finset.mem_union, Radix.sortWrites, Finset.mem_insert,
    Radix.mem_writes, mem_scanWrites]
  omega

/-- Actual in-place binary scatters followed by the scan. The output tail
is unchanged even relative to the memory before the first scatter. -/
theorem sortDistinct_run (lay : Radix.Layout w src ids u b b) (fresh : Fresh w src ids out u)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (args : Radix.Args m src ids u 1)
    (keys : KeysAt m src f) (len : xs.length = u) (input : WordsAt m ids (Radix.encode xs))
    (count : m 206 = (b : ℤ)) (ptr : m 204 = (out : ℤ)) :
    Runs w sortDistinct m ((b*(65*u+27)+3)+(23*u+9))
      (sortDistinctWrites ids out u) (Result m src ids out b f xs) := by
  apply (Radix.sortIDs_run lay bound wide args keys len input count).seq
  intro v fr sorted
  have hd := lay.destHigh
  have dest : v 204 = (out : ℤ) := by
    refine (fr _ ?_).trans ptr
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega
  apply (scan_sorted_run (fresh.layout lay bound) len sorted dest).result
  intro z _ result
  refine ⟨result.sorted, result.dest, result.output.words, result.output.count,
    result.output.bound, result.output.spec, ?_⟩
  intro j hj hu
  apply (result.output.untouched j hj hu).trans
  have high := fresh.high
  have sep := fresh.array
  unfold apart at sep
  apply fr
  simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
  omega

end CVPRelease.Distinct
