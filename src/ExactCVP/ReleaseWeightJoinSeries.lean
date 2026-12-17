import ExactCVP.ReleaseWeightJoinRuns

/-! # The actual prefix array of the reverse reader's series table -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open ReverseRAM (seriesTable)
open Suffix (lookup total)

def precision (N n : ℕ) := ScalarBounds.bits N + Nat.pow n 3 + 3

theorem precision_pos (N n : ℕ) : 0 < precision N n := by unfold precision; omega

/-- A reusable physical table. Both the weight and prefix arrays are resident at return. -/
structure Shared {N : ℕ} (o b : ℕ) (T : Suffix.Table N) (s : Memory) : Prop where
  weight : ∀ i : Fin N, s (weights o N+i.val) = (lookup T i : ℤ)
  certificate : ∃ start, Prefix.PrefixResult start (weights o N) (sums o N) (List.ofFn (lookup T)) s
  mass : s 25 = (total T : ℤ)
  last : s (sums o N+(N-1)) = s 25
  range : 2^b ≤ total T ∧ total T ≤ N*2^b
  bound : ∀ i : Fin N, (lookup T i).size ≤ b+1

variable {W : Window} {s : Memory} {N o b p m d r k n w e f : ℕ} {T : Suffix.Table N}

theorem Shared.positive (h : Shared o b T s) : 0 < total T :=
  (Nat.two_pow_pos b).trans_le h.range.1

/-- Inclusive entries in the form used by the physical binary search. -/
theorem Shared.cell (h : Shared o b T s) (i : Fin N) :
    s (sums o N+i.val) = (Weights.cumulative (lookup T) i : ℤ) := by
  obtain ⟨_, cert⟩ := h.certificate
  exact Lookup.cell_eq cert i

theorem Shared.sum (h : Shared o b T s) (i : Fin N) :
    s (sums o N+i.val) = (((List.ofFn (lookup T)).take (i.val+1)).sum : ℤ) := by
  obtain ⟨_, cert⟩ := h.certificate
  exact cert.cell (by simp)

theorem Shared.data_bits (h : Shared o b T s) :
    bits (s 25) ≤ b+1+addressBits N ∧
      ∀ i : Fin N, bits (s (weights o N+i.val)) ≤ b+1 ∧
        bits (s (sums o N+i.val)) ≤ b+1+addressBits N := by
  obtain ⟨_, cert⟩ := h.certificate
  have all := cert.data_bits (b := b+1) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Nat.size_le.mp (h.bound i))
  rw [List.length_ofFn] at all
  refine ⟨all.1, fun i => ⟨?_, all.2 _ i.isLt⟩⟩
  rw [h.weight]
  exact h.bound i

theorem Shared.tickets (h : Shared o b T s) {t : ℕ} (ht : t < total T) :
    ∃! i, Prefix.TicketCell s (sums o N) N t i := by
  obtain ⟨_, cert⟩ := h.certificate
  have small : t < (List.ofFn (lookup T)).sum := by
    rw [List.sum_ofFn, ← Suffix.total_eq_sum]
    exact ht
  simpa only [List.length_ofFn] using cert.tickets small

theorem Shared.interval (h : Shared o b T s) (t : ℕ) (i : Fin N) :
    Prefix.TicketCell s (sums o N) N t i.val ↔
      Weights.prefixMass (lookup T) i ≤ t ∧ t < Weights.cumulative (lookup T) i := by
  obtain ⟨_, cert⟩ := h.certificate
  have hi : i.val < (List.ofFn (lookup T)).length := by simp
  simpa only [List.length_ofFn, List.getElem_ofFn, Lookup.mass_before, Weights.cumulative]
    using cert.ticket_iff (t := t) hi

variable {B : Basis m (15*d+r)} {t : Fin m → ℚ} {xs : List (Coeff (15*d+r-k))}
  {pos : 0 < xs.length} {Q : ℚ}

/-- The two identifications share the same memory and the same row numbering. -/
structure SeriesResult (p : ℕ) (B : Basis m (15*d+r)) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (15*d+r-k))) (pos : 0 < xs.length) (Q : ℚ) (n : ℕ) (s : Memory) : Prop where
  physical : Result p B t k xs pos Q (precision xs.length n) s
  shared : Shared (scoreBase p m (15*d+r-k) xs.length) (precision xs.length n)
    (seriesTable B t xs pos Q n) s

theorem Result.series (res : Result p B t k xs pos Q (precision xs.length n) s)
    (full : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r) (hq : 0 < Q) :
    SeriesResult p B t k xs pos Q n s := by
  obtain ⟨mass, cert⟩ := Weighted.prefixes t B full hk xs pos Q n res.built
  have cells := res.built.table.cell
  rw [Weighted.values t B full hk, Fraction.value_ofRat] at cells
  exact ⟨res, cells, cert, mass, res.built.last,
    IntegerTable.total_bounds (RationalReader.score B t xs.get) pos Q (precision xs.length n) hq,
    IntegerTable.lookup_size (RationalReader.score B t xs.get) pos Q (precision xs.length n) hq⟩

/-- The minimum left in registers 215 and 216 is an actual, unreduced input pair. -/
theorem SeriesResult.minimum (out : SeriesResult p B t k xs pos Q n s)
    (full : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r) :
    ∃ i : Fin xs.length, s 215 = GramScale.numerator B t k (xs.get i) ∧
      s 216 = GramScale.common B t k * GramScale.common B t k ∧
      RationalReader.score B t xs.get i = Suffix.minimum (RationalReader.score B t xs.get) pos := by
  obtain ⟨i, best, least⟩ := out.physical.built.table.best
  obtain ⟨num, den⟩ := Weighted.input_spec B t full hk xs.get i
  refine ⟨i, best.num.trans num, best.den.trans den, ?_⟩
  rw [← Weighted.values t B full hk]
  exact least

theorem SeriesResult.cell (out : SeriesResult p B t k xs pos Q n s) (i : Fin xs.length) :
    s ((s 223).toNat+i.val) = (Weights.cumulative (lookup (seriesTable B t xs pos Q n)) i : ℤ) := by
  rw [out.physical.built.address, Int.toNat_natCast]
  exact out.shared.cell i

/-- The requested precision is a header value. The program is independent of n. -/
theorem series_runs (full : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r)
    (pos : 0 < xs.length) (hq : 0 < Q)
    (high : 258 ≤ p) (top : limit (scoreBase p m (15*d+r-k) xs.length) xs.length ≤ W.hi)
    (size : Bounds B t k xs Q w e f)
    (wide : width w m (15*d+r-k) e f (precision xs.length n) ≤ W.width)
    (entry : Input p B t k xs Q (precision xs.length n) s) :
    Runs W text s (ticks m (15*d+r-k) xs.length (precision xs.length n))
      (writes (scoreBase p m (15*d+r-k) xs.length) xs.length) (SeriesResult p B t k xs pos Q n) :=
  (runs full hk pos hq (precision_pos ..) high top size wide entry).result
    fun _ _ result => result.series full hk hq

#print axioms precision
#print axioms precision_pos
#print axioms Shared.positive
#print axioms Shared.cell
#print axioms Shared.sum
#print axioms Shared.data_bits
#print axioms Shared.tickets
#print axioms Shared.interval
#print axioms Result.series
#print axioms SeriesResult.minimum
#print axioms SeriesResult.cell
#print axioms series_runs
end CVPRelease.WeightJoin
