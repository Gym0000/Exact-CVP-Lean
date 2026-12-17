import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseNetBounds
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseClipRAMMixed
import ExactCVP.ReleaseClipRAMFinish

/-!
# In-place movement clipping on the LinftySVP RAM

The scalar entry is a 73-instruction returning fragment. Cells 210–214
hold m, n, the original cleared matrix base, the zero workspace base
and the raw vector base. Cells 217 and 218 hold the positive scale and
the exponent. All seven arguments survive. Only 20–29, 202, 220–222,
256, the m workspace cells and the n vector cells may be written.

* `release` gives the full contract using the highest exclusive end of
  the three buffers. `clip_placed` accepts a caller-selected window.
  `clip_from_memory` reads both arrays from entry memory.
* `clip_store_at` identifies the actual instruction tick of each high
  store. The acceptance path never stores to the coefficient array.
  The signed excess in 222 is zero on the accepted boundary.
* `setup_run` creates a reusable zero target and squared threshold.
  `apply_run` consumes and preserves them.
* `prepared_placed` reads the scale in 220 from DenomRAM.Prepared,
  uses 217 as scratch, and restores 220 and the prepared table.
* `finish_placed` joins MatVec.finish_placed to the clipper through real
  descriptor copies. It handles all plans and optional replies.
* `keep_run` and `batch_placed` clip a resident table in descending order.
  215 and 216 supply its count and base. 214, 223 and 224 are local.
  `batch_reads` counts exactly l*m*(2*n+1) indirect loads.

All high regions can contain arbitrary stale values outside the named
inputs. Frame sizes count permitted destinations, including on branches
that use only a subset. Word widths concern magnitude bits. Relocation
enters the charge via the bit lengths of the data and code endpoints.
-/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt)

variable {s : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}

def high (p q r m n : ℕ) := max (p+m*n) (max (q+m) (r+n))

theorem sum_width (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  have h := LinftySVP.Algorithm.bits_add_bound (a : ℤ) (b : ℤ) (L := a.size+b.size)
    (Nat.le_add_right ..) (Nat.le_add_left ..)
  rw [← Nat.cast_add] at h
  exact h

theorem max_width {a b k : ℕ} (ha : a.size ≤ k) (hb : b.size ≤ k) : (max a b).size ≤ k := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Relocation only needs the sizes of the incoming pointers and PC.
The dimensions contribute their bit lengths even in the product m*n. -/
theorem endpoint_width (p q r m n pc : ℕ) :
    (max (high p q r m n) (pc+73)).size ≤
      p.size + q.size + r.size + pc.size + m.size + n.size + 8 := by
  have prod : (m*n).size ≤ m.size+n.size := by
    have h := LinftySVP.Algorithm.bits_mul_bound (m : ℤ) (n : ℤ)
    rw [← Nat.cast_mul] at h
    exact h
  have := sum_width p (m*n)
  have := sum_width q m
  have := sum_width r n
  have := sum_width pc 73
  have : (73 : ℕ).size = 7 := by decide
  exact max_width (max_width (by omega) (max_width (by omega) (by omega))) (by omega)

/-- With w also covering the input descriptors and entry PC, the
logarithmic charge has a polynomial bound using only w, m, n and u. -/
theorem polynomial {pc : ℕ} (hp : p.size ≤ w) (hq : q.size ≤ w) (hr : r.size ≤ w)
    (hpc : pc.size ≤ w) (m n u : ℕ) :
    charge (high p q r m n) (pc+73) w m n u ≤
      (1 + 3*(4*w + m + n + 8) + (8*w + 2*m + 3*n + 2*u + 14)^2) *
        (m*(10*n+23) + 5*u + 6*n + 32) := by
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have := endpoint_width p q r m n pc
  have := width_bound w m n u
  unfold charge tickPrice wordBound budget
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add (by omega)
  apply Nat.pow_le_pow_left
  omega

/-- Adjacent buffers, with no gaps or padding for zero dimensions. -/
theorem packed_layout (m n w u : ℕ) :
    Layout (window (258+m*n+m+n) w m n u) 258 (258+m*n) (258+m*n+m) m n :=
  ⟨⟨by decide, by omega, by omega, by change 258+m*n ≤ 258+m*n+m+n; omega,
    by change 258+m*n+m ≤ 258+m*n+m+n; omega, le_rfl⟩,
    apart_disjoint (.inl le_rfl), apart_disjoint (.inl (Nat.le_add_right ..)),
    apart_disjoint (.inl le_rfl)⟩

/-- Uniform agreement for every input vector that fits, with no
independence, sampler, rank, nonzero-dimension or freshness hypotheses.
A caller can continue directly from the live return state. -/
theorem release (hp : 258 ≤ p) (hq : 258 ≤ q) (hr : 258 ≤ r)
    (xq : Disjoint (rg p (m*n)) (rg q m)) (xr : Disjoint (rg p (m*n)) (rg r n))
    (qr : Disjoint (rg q m) (rg r n))
    (h : Input p q r u e X z s) (scaled : Scaled A X e)
    (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w) :
    let H := high p q r m n
    let W := window H w m n u
    let k := ticks m n u (Moves.inside A u z)
    let E := writes q r m n
    Runs W clipText s (budget m n u) E (fun y =>
      Clipped p q r u w e A X z y ∧ SameOutside E s y ∧ RowAt y r (Moves.clip A u z)) ∧
    PrefixIn clipText s k E ∧ E.card = m+n+15 ∧
    ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (clipProgram x.pc) →
      ∃ b, Returned W (x.pc+73) P x b 73 k (budget m n u) E
          (clipLog p q r u X z (Moves.inside A u z)) ∧
        Clipped p q r u w e A X z b.mem ∧
        run P k x = PMF.pure b ∧ b.pc = x.pc+73 ∧ b.halted = false ∧
        b.time ≤ x.time + charge H (x.pc+73) w m n u ∧
        SpaceBound W (x.pc+73) P x k (m+n+15) ∧
        (∀ j ≤ k, ∀ c ∈ (run P j x).support,
          SameOutside E s c.mem ∧ ∀ i ∈ rg p (m*n), c.mem i = s i) ∧
        (∀ fuel, run P (k+fuel) x = run P fuel b) := by
  intro H W k E
  have lay : Layout W p q r m n :=
    ⟨⟨hp,hq,hr,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩,xq,xr,qr⟩
  have wide := window_wide H w m n u
  obtain ⟨runClip, pre, _⟩ := clip_contract lay h scaled hx hz he wide
  refine ⟨runClip, pre, space lay, ?_⟩
  rintro P x rfl live here
  obtain ⟨b, ret, out⟩ := clip_placed lay h scaled hx hz he wide live here le_rfl
  refine ⟨b, ret, out, ret.span.run, ret.next, ret.live, ret.time, clip_space lay hx hz wide ret,
    fun j hj c hc => ?_, fun fuel => ?_⟩
  · have fr := ret.frame j hj c hc
    exact ⟨fr, (lay.preserved fr).2⟩
  · rw [run_add, ret.span.run, PMF.pure_bind]

#print axioms clipText
#print axioms clipProgram
#print axioms setupText
#print axioms applyText
#print axioms preparedText
#print axioms preparedProgram
#print axioms finishText
#print axioms finishProgram
#print axioms batchText
#print axioms batchProgram
#print axioms Scaled.clip_eq
#print axioms setup_run
#print axioms apply_run
#print axioms clip_run
#print axioms clip_contract
#print axioms clip_store_at
#print axioms clip_placed
#print axioms clip_from_memory
#print axioms prepared_run
#print axioms prepared_placed
#print axioms finish_run
#print axioms finish_placed
#print axioms batch_run
#print axioms batch_placed
#print axioms keep_run
#print axioms keep_placed
#print axioms batch_reads
#print axioms batch_space_bound
#print axioms charge_bound
#print axioms polynomial
#print axioms sum_width
#print axioms max_width
#print axioms endpoint_width
#print axioms packed_layout
#print axioms release
#print axioms no_rows
#print axioms no_columns
#print axioms empty_batch
#print axioms Test.denominators
#print axioms Test.equality
#print axioms Test.rejected
#print axioms Test.mixed
#print axioms Test.long_exponent

end CVPRelease.ClipRAM
