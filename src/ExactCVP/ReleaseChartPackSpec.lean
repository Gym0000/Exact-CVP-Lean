import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # Storage for one cut, shared by every tree at that cut -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)


/-- The caller supplies raw integer variance words. No coprimality is required. -/
structure Plan (d r c : ℕ) where
  hk : c ≤ 15*d+r
  g : ℕ
  F : ℕ
  nOrig : ℕ
  j : ℕ
  num : ℤ
  den : ℤ
  high : 257 < g
  old : g + CacheRAM.cells (15*d+r) ≤ F

variable {d r c l : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

/-- A uniform width for the integer cache including the predecessor array. -/
def cacheBits (B : Cache l) :=
  ScalarBounds.bits B.denominator.natAbs +
  RationalReader.maximum fun i =>
    max (max (ScalarBounds.bits (B.before i).natAbs) (ScalarBounds.bits (B.target i).natAbs))
      (RationalReader.maximum fun j => ScalarBounds.bits (B.entries i j).natAbs)

structure Small (B : Cache l) (w : ℕ) : Prop where
  scale : bits B.denominator ≤ w
  before : ∀ i, bits (B.before i) ≤ w
  target : ∀ i, bits (B.target i) ≤ w
  entry : ∀ i j, bits (B.entries i j) ≤ w

theorem small (B : Cache l) : Small B (cacheBits B) := by
  unfold cacheBits
  simp only [ScalarBounds.bits_eq_size]
  refine ⟨Nat.le_add_right .., ?_, ?_, ?_⟩
  · intro i
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (RationalReader.le_maximum _ i)
    exact (le_max_left ..).trans (le_max_left ..)
  · intro i
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (RationalReader.le_maximum _ i)
    exact (le_max_right ..).trans (le_max_left ..)
  · intro i j
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (RationalReader.le_maximum _ i)
    exact (RationalReader.le_maximum (fun j => (B.entries i j).natAbs.size) j).trans (le_max_right ..)

namespace Plan
variable (a) (B : Cache (15*d+r))

def J := a.j+1
def Q : ℚ := (a.num : ℚ) / (a.den : ℚ)
def precision := a.nOrig^3
def target := a.F+c*(15*d+r)
def delta := a.target+c
def pairs := a.delta+c
def next := a.pairs+2*c
def bases : VarianceRAM.Bases :=
  ⟨CacheRAM.predecessors a.g (15*d+r), CacheRAM.diagonals a.g (15*d+r), a.delta, a.pairs⟩
def rawBits := ScalarBounds.bits a.num.natAbs + ScalarBounds.bits a.den.natAbs + 1
def H := cacheBits B + a.rawBits + a.J + 16
def window : Window :=
  ⟨258, a.next+a.J+16, VarianceRAM.width c (a.H B) a.precision + 3*a.nOrig, Nat.le_refl _⟩

/-- Only the arithmetic part of this request is used to specify diagonal words. -/
def shape : ShearMatrixRAM.Request := ⟨d,r,a.J,0,0,0,0,fun _ => false⟩
def fields := VarianceRAM.fields B a.shape.M a.J a.hk a.Q

theorem fields_eq (M : CVP.BinaryFiber.Maps (15*d) r) :
    a.fields B = VarianceRAM.fields B M a.J a.hk a.Q :=
  VarianceRAM.fields_independent ..

theorem front : 257 < a.F := a.high.trans_le ((Nat.le_add_right ..).trans a.old)

theorem limit : CacheRAM.denominator a.g (15*d+r) < a.F := by
  have h := a.old
  unfold CacheRAM.cells at h
  unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets
  omega

theorem separate : VarianceRAM.Separate a.bases c := by
  have h := a.limit
  have := a.high
  have := a.hk
  unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bases, CacheRAM.predecessors, CacheRAM.diagonals, CacheRAM.targets, pairs, delta, target]
  all_goals first | omega | exact apart_disjoint (.inr (by omega))

theorem layout : VarianceRAM.Layout (a.window B) a.bases c (a.H B) a.precision := by
  have h := a.limit
  have := a.hk
  unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets at h
  refine ⟨a.separate, ?_, ?_, ?_, ?_, Nat.le_add_right ..⟩ <;>
    simp only [window, bases, CacheRAM.predecessors, CacheRAM.diagonals, CacheRAM.targets,
      next, pairs, delta, target] <;> omega

theorem wide : a.H B ≤ ((a.window B).env 0).width := (a.layout B).field

theorem raw : bits a.num ≤ a.rawBits ∧ bits a.den ≤ a.rawBits ∧ 1 ≤ a.rawBits := by
  simp only [rawBits, ScalarBounds.bits_eq_size, bits, FasterSVP.RAM.bits]
  omega

theorem fits (q : ScalarBounds.ratBits a.Q ≤ a.rawBits) :
    (a.fields B).fieldBits ≤ a.H B := by
  have h := small B
  have ⟨x,y⟩ := ScalarBounds.ratBits_le.mp q
  apply (a.fields B).fits.mpr
  unfold H
  refine ⟨⟨x.trans (by omega),y.trans (by omega)⟩,h.scale.trans (by omega),fun i =>
    ⟨(h.before _).trans (by omega), (h.entry _ _).trans (by omega), ?_⟩⟩
  apply (ShearRAM.shear_word a.shape.M a.J (i.castLE a.hk) (i.castLE a.hk)).trans
  unfold ShearRAM.shearBits
  omega

end Plan

structure Input (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop where
  cache : CacheRAM.Materialized a.g C s
  dim : s 100 = (d : ℤ)
  rest : s 101 = (r : ℤ)
  level : s 102 = (a.j : ℤ)
  cursor : s 113 = (a.F : ℤ)
  rank : s 153 = ((15*d+r : ℕ) : ℤ)
  orig : s 154 = (a.nOrig : ℤ)
  cut : s 156 = (c : ℤ)
  base : s 210 = (a.g : ℤ)
  num : s 212 = a.num
  den : s 213 = a.den

/-- Signed data in their original row order. -/
structure Copied (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop where
  lines : WordsAt s a.F (zm (ShearRAM.cacheLines C a.hk))
  targets : WordsAt s a.target (vw (ShearRAM.cacheTargets C a.hk))

theorem Copied.keep {E : Finset ℕ} (h : Copied a C s) (f : SameOutside E s u)
    (miss : ∀ i, a.F ≤ i → i < a.delta → i ∉ E) : Copied a C u := by
  refine ⟨wordsAt_frame h.lines f ?_, wordsAt_frame h.targets f ?_⟩
  · rw [ShearRAM.matrix_length]
    apply Finset.disjoint_right.mpr
    intro i hi
    rw [mem_rg] at hi
    exact miss _ hi.1 (hi.2.trans_le (Nat.le_add_right ..))
  · rw [vw, List.length_ofFn]
    apply Finset.disjoint_right.mpr
    intro i hi
    rw [mem_rg] at hi
    exact miss _ ((Nat.le_add_right ..).trans hi.1) hi.2

#print axioms Plan.window
#print axioms Plan.fields
#print axioms Plan.fits

end CVPRelease.ChartPack
