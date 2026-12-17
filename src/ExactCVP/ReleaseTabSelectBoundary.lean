import ExactCVP.ReleaseTabSelectPrice

/-! Runs at zero length, zero stride, negative margin and arbitrarily
large valid output length. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {p n base : ℕ} {c : Scalars} {X : IntTable p n} {y : Fin p → ℤ}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ} {s : Memory} {xs : List (Coeff n)}

theorem empty_run (hi : 258 ≤ base) (h : Input (adjacent base p n 0) c X y [] s)
    (rep : Represents c X y A t qSq) :
    Runs (sizedWindow base c X y []) selector s (ticks p n 0 0 0)
      (footprint (adjacent base p n 0) 0 n 0 0)
      (fun z => z 215 = 0 ∧ z 200 = 0 ∧ z 22 = 1 ∧ z 46 = -1 ∧ z 220 = 0 ∧
        z 41 = 0 ∧ TrimRAM.readIDs z = [] ∧ TrimRAM.readRows n z = []) := by
  have run := adjacent_run (xs := []) hi h rep
  rw [DedupPayload.dataWidth_empty] at run
  apply run.result
  intro z _ done
  have zero : z 41 = 0 := done.length
  have cap : z 22 = 1 := by simpa using done.cap
  have diff := done.returned.1
  refine ⟨done.active, by simpa using done.exponent, cap, by omega, ?_, zero, ?_, done.read⟩
  · rw [done.physical.index.ready.low, TrimRAM.minimum, dite_eq_right (by change ¬0 < (0 : ℕ); decide)]
  · simp [TrimRAM.readIDs, zero]

theorem all_kept {δ : ℚ} {f : Coeff n → ℚ}
    (ok : ∀ z ∈ xs, ∀ y ∈ xs, f z ≤ f y + δ) :
    select f δ xs = distinct xs := by
  simp only [select]
  cases obs : TableRows.minimum f (distinct xs) with
  | none => exact ((TableRows.minimum_eq_none ..).mp obs).symm
  | some a =>
    obtain ⟨⟨b, hb, rfl⟩, _⟩ := (TableRows.minimum_eq_some ..).mp obs
    apply List.filter_eq_self.mpr
    intro z hz
    rw [decide_eq_true_eq, RationalChart.Exact.add_eq]
    exact ok z (TableRows.mem_distinct.mp hz) b (TableRows.mem_distinct.mp hb)

/-- Two empty tuples are one observation, even with no payload words. -/
theorem zero_stride_run {X : IntTable p 0} {A : Basis p 0} (z : Coeff 0)
    (hi : 258 ≤ base) (h : Input (adjacent base p 0 2) c X y [z,z] s)
    (rep : Represents c X y A t qSq) (nonneg : 0 ≤ qSq) :
    Runs (sizedWindow base c X y [z,z]) selector s (ticks p 0 2 0 1)
      (footprint (adjacent base p 0 2) 2 0 1 1)
      (fun v => v 215 = 1 ∧ v 41 = 1 ∧ v 22 = 4 ∧ v 46 = -3 ∧ TrimRAM.readRows 0 v = [z]) := by
  have one : distinct [z,z] = [z] := by rw [TableRows.distinct_eq]; simp
  have all : answer c A t qSq [z,z] = [z] := by
    rw [answer, all_kept, one]
    intro x hx b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hb
    rw [hx, hb, TableRows.margin_eq]
    exact le_add_of_nonneg_right (by positivity)
  have run := adjacent_run (xs := [z,z]) hi h rep
  rw [DedupPayload.dataWidth_zero_dim, one, all] at run
  apply run.result
  intro v _ result
  have act := result.active
  have length := result.length
  rw [one] at act
  rw [all] at length
  have cap : v 22 = 4 := by
    rw [result.cap, show [z,z].length.size = 2 from (show Nat.size 2 = 2 by decide)]
    decide
  have diff := result.returned.1
  exact ⟨act, length, cap, by change v 41 = 1 at length; omega, result.read.trans all⟩

theorem negative_run (hi : 258 ≤ base)
    (h : Input (adjacent base p n xs.length) c X y xs s) (rep : Represents c X y A t qSq)
    (neg : margin c.n₀ qSq < 0) :
    Runs (sizedWindow base c X y xs) selector s
      (ticks p n xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (footprint (adjacent base p n xs.length) xs.length n (distinct xs).length 0)
      (fun v => v 41 = 0 ∧ v 46 < 0 ∧ TrimRAM.readRows n v = [] ∧
        ∀ i < xs.length*n, v ((adjacent base p n xs.length).out+i) =
          s ((adjacent base p n xs.length).out+i)) := by
  have none : answer c A t qSq xs = [] := by
    rw [answer, ← trim_distinct, CleanList.trim_negative _ _ neg]
  have run := adjacent_run hi h rep
  rw [none] at run
  apply run.result
  intro v fr done
  exact ⟨by rw [done.length, none]; rfl, done.slack, done.read.trans none,
    fun i lt => (preserved hi (distinct_le xs) (Nat.zero_le _) fr).outputTail i
      (by simp) lt⟩

namespace Boundary

def line (u : ℕ) : List (Coeff 1) := List.ofFn fun i : Fin u => fun _ => (i.val : ℤ)
def unit : Basis 1 1 := fun _ _ => 1
def wide (u : ℕ) : Scalars := ⟨1, 3, 2*(u:ℤ)^2, 2⟩

theorem line_distinct (u : ℕ) : distinct (line u) = line u := by
  rw [TableRows.distinct_eq]
  apply List.Nodup.dedup
  apply List.nodup_ofFn_ofInjective
  intro i j eq
  exact Fin.ext (Int.ofNat_inj.mp (congrFun eq 0))

theorem line_all (u : ℕ) :
    answer (wide u) unit 0 ((u:ℚ)^2) (line u) = line u := by
  rw [answer, all_kept, line_distinct]
  intro x hx b _
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  simp only [TableRows.score_eq, CVPBase.Distance.squared, unit, Fin.sum_univ_one, one_mul,
    Pi.zero_apply, sub_zero, Int.cast_natCast, TableRows.margin_eq, wide, Nat.cast_one, one_pow]
  have le : (i.val : ℚ) ≤ u := by exact_mod_cast i.isLt.le
  exact (pow_le_pow_left₀ (by positivity) le 2).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem line_rep (u : ℕ) :
    Represents (wide u) (fun _ _ => 3) (fun _ => 0) unit 0 ((u:ℚ)^2) := by
  refine ⟨by norm_num [wide], fun _ _ => ?_, fun _ => ?_, by norm_num [wide], ?_⟩ <;>
    norm_num [wide, unit]

/-- Even a full-rank table of u different, valid points returns all u.
The original fraction is deliberately redundant and the scale is three. -/
theorem large_run (u : ℕ) (hi : 258 ≤ base)
    (h : Input (p := 1) (adjacent base 1 1 u) (wide u) (fun _ _ => 3) (fun _ => 0) (line u) s) :
    Runs (sizedWindow base (wide u) (p := 1) (fun _ _ => 3) (fun _ => 0) (line u))
      selector s (ticks 1 1 u (DedupPayload.dataWidth (line u).get) u)
      (footprint (adjacent base 1 1 u) u 1 u u)
      (fun v => v 41 = (u : ℤ) ∧ v 46 < 0 ∧ v 22 = ((2^u.size : ℕ) : ℤ) ∧
        TrimRAM.readRows 1 v = line u) := by
  have len : (line u).length = u := List.length_ofFn
  have h' : Input (p := 1) (adjacent base 1 1 (line u).length) (wide u)
      (fun _ _ => 3) (fun _ => 0) (line u) s := by rw [len]; exact h
  have run := adjacent_run hi h' (line_rep u)
  simp only [line_distinct, line_all, len] at run
  apply run.result
  intro v _ done
  exact ⟨by rw [done.length, line_all, len], done.slack, by rw [done.cap, len],
    done.read.trans (line_all u)⟩

end Boundary

#print axioms empty_run
#print axioms zero_stride_run
#print axioms negative_run
#print axioms Boundary.large_run

end CVPRelease.TabSelect
