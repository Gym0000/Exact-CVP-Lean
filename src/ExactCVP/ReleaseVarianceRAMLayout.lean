import ExactCVP.ReleaseVarianceRAMText

/-! # Caller memory and the bounds used to charge the program -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


/-- The three read-only arrays may alias each other. -/
structure Bases where
  d : ℕ
  e : ℕ
  delta : ℕ
  qs : ℕ

structure Separate (a : Bases) (k : ℕ) : Prop where
  dHigh : 256 < a.d
  eHigh : 256 < a.e
  deltaHigh : 256 < a.delta
  qsHigh : 256 < a.qs
  dApart : Disjoint (rg a.qs (2*k)) (rg a.d k)
  eApart : Disjoint (rg a.qs (2*k)) (rg a.e k)
  deltaApart : Disjoint (rg a.qs (2*k)) (rg a.delta k)

structure Layout (W : Window) (a : Bases) (k H p : ℕ) : Prop extends Separate a k where
  dEnd : a.d+k ≤ W.hi
  eEnd : a.e+k ≤ W.hi
  deltaEnd : a.delta+k ≤ W.hi
  qsEnd : a.qs+2*k ≤ W.hi
  wide : width k H p ≤ W.width

def window (a : Bases) (k H p : ℕ) : Window :=
  ⟨258, max (max (a.d+k) (a.e+k)) (max (a.delta+k) (a.qs+2*k)), width k H p, Nat.le_refl _⟩

/-- Only the two reverse controls used by the scan and the precision are required.
The other controls survive unchanged, including for an empty prefix. -/
structure Input {k : ℕ} (x : Data k) (a : Bases) (p : ℕ) (m : Memory) : Prop where
  dp : m 200 = (a.d : ℤ)
  ep : m 201 = (a.e : ℤ)
  deltaPtr : m 202 = (a.delta : ℤ)
  scale : m 203 = x.D
  num : m 204 = x.Q.num
  den : m 205 = (x.Q.den : ℤ)
  cut : m 251 = (k : ℤ)
  dst : m 252 = (a.qs : ℤ)
  prec : m 255 = (p : ℤ)
  ds : ∀ i : Fin k, m (a.d+i.val) = x.d i
  es : ∀ i : Fin k, m (a.e+i.val) = x.e i
  deltas : ∀ i : Fin k, m (a.delta+i.val) = x.delta i

variable {k H p : ℕ} {W : Window} {m u : Memory} {x : Data k} {a : Bases}

def descriptor (x : Data k) (a : Bases) : List ℤ :=
  [a.d, a.e, a.delta, x.D, x.Q.num, x.Q.den]

theorem input_iff :
    Input x a p m ↔ WordsAt m 200 (descriptor x a) ∧
      m 251 = (k : ℤ) ∧ m 252 = (a.qs : ℤ) ∧ m 255 = (p : ℤ) ∧
      WordsAt m a.d (vw x.d) ∧ WordsAt m a.e (vw x.e) ∧ WordsAt m a.delta (vw x.delta) := by
  simp only [descriptor, wordsAt_cons, wordsAt_nil, and_true, CenterRAM.coord_fields]
  constructor
  · intro h
    exact ⟨⟨h.dp, h.ep, h.deltaPtr, h.scale, h.num, h.den⟩,
      h.cut, h.dst, h.prec, h.ds, h.es, h.deltas⟩
  · rintro ⟨⟨dp, ep, sp, D, num, den⟩, cut, dst, prec, ds, es, deltas⟩
    exact ⟨dp, ep, sp, D, num, den, cut, dst, prec, ds, es, deltas⟩

theorem tight (sep : Separate a k) (H p : ℕ) : Layout (window a k H p) a k H p :=
  ⟨sep, (le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..), le_rfl⟩

namespace Layout

variable (l : Layout W a k H p)
include l

theorem room : 256 < W.hi := l.qsHigh.trans_le ((Nat.le_add_right ..).trans l.qsEnd)

theorem cut : k ≤ W.hi := (Nat.le_add_left ..).trans l.dEnd

theorem word : width k H p ≤ (W.env 0).width :=
  l.wide.trans (by simp only [Window.env]; omega)

theorem raw : rawWidth H + 2 ≤ (W.env 0).width := by
  apply le_trans _ l.word
  unfold width
  omega

theorem field : H ≤ (W.env 0).width := by
  apply le_trans _ l.raw
  unfold rawWidth
  omega

theorem pair (i : Fin k) : a.qs + 2*i.val + 1 < W.hi := by have := l.qsEnd; omega

end Layout

theorem keep_high {dst j : ℕ} (fr : SameOutside (writes dst k) m u)
    (hi : 256 < j) (sep : j ∉ rg dst (2*k)) : u j = m j := by
  apply fr
  rw [mem_writes]
  rw [mem_rg] at sep
  omega

theorem Input.frame (h : Input x a p m) (sep : Separate a k)
    (fr : SameOutside (writes a.qs k) m u) : Input x a p u := by
  have high := sep.qsHigh
  have array {ptr : ℕ} (lo : 256 < ptr) (apart : Disjoint (rg a.qs (2*k)) (rg ptr k))
      (i : Fin k) : u (ptr+i.val) = m (ptr+i.val) :=
    keep_high fr (by omega) (fun hit => Finset.disjoint_left.mp apart hit
      (mem_rg.mpr ⟨by omega, by omega⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => (array sep.dHigh sep.dApart i).trans (h.ds i),
    fun i => (array sep.eHigh sep.eApart i).trans (h.es i),
    fun i => (array sep.deltaHigh sep.deltaApart i).trans (h.deltas i)⟩
  all_goals
    refine (fr _ (by rw [mem_writes]; omega)).trans ?_
    first | exact h.dp | exact h.ep | exact h.deltaPtr | exact h.scale | exact h.num |
      exact h.den | exact h.cut | exact h.dst | exact h.prec

theorem temp_scan (dst k : ℕ) : temps ⊆ scanWrites dst k :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem scan_sub (dst k : ℕ) : scanWrites dst k ⊆ writes dst k :=
  Finset.subset_union_left

theorem temp_sub (dst k : ℕ) : temps ⊆ writes dst k :=
  (temp_scan dst k).trans (scan_sub dst k)

#print axioms window
#print axioms descriptor
#print axioms input_iff
#print axioms Input.frame

end CVPRelease.VarianceRAM
