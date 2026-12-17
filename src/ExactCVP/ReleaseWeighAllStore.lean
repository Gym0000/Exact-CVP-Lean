import ExactCVP.ReleaseWeighAllMinimum

/-!
# Second pass and storage invariant

The weight of row i is returned in 20. One addition forms the destination
address in 21 and an indirect store writes the result. No destination cell
is read before being written.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- Both half-open ranges fit. Either order, including adjacency, is valid. -/
structure Layout (W : Window) (a d N : ℕ) : Prop extends Segment W a N where
  dst : 257 < d
  separated : apart a (2*N) d N
  writeEnd : d + N ≤ W.hi

structure Params (m : Memory) (d b : ℕ) (Q : Fraction) : Prop where
  precision : m 210 = (b : ℤ)
  scaleNum : m 217 = Q.num
  scaleDen : m 218 = (Q.den : ℤ)
  destination : m 222 = (d : ℤ)

/-- Complete entry memory contract for the two passes. -/
structure Inputs {N : ℕ} (m : Memory) (a d b : ℕ) (v : Fin N → Fraction) (Q : Fraction) : Prop
    extends Source m a v, Params m d b Q

def publish : Text := .seq (.atom (.add r[21] r[222] r[33])) (.atom (.store r[21] r[20]))

def weightStep : Text := .seq rowText publish

def stepWrites (d N : ℕ) : Finset ℕ := rowWrites ∪ rg d N

@[simp] theorem mem_stepWrites {k d N : ℕ} : k ∈ stepWrites d N ↔
    k = 256 ∨ (20 ≤ k ∧ k < 32) ∨ (47 ≤ k ∧ k < 49) ∨
    (200 ≤ k ∧ k < 204) ∨ (211 ≤ k ∧ k < 213) ∨ (d ≤ k ∧ k < d+N) := by
  simp only [stepWrites, IntegerTable.rowWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg, GaussRAM.mem_writes]
  omega

variable {W : Window} {m u : Memory} {N a d b k : ℕ} {Q lo : Fraction}
    {v : Fin N → Fraction} {T : Suffix.Table N}

/-- Extensional contents of the processed part of the output array. -/
def Filled (T : Suffix.Table N) (d k : ℕ) (m : Memory) : Prop :=
  ∀ i : Fin N, i.val < k → m (d+i.val) = (lookup T i : ℤ)

structure FillInv (T : Suffix.Table N) (d b : ℕ) (lo Q : Fraction) (k : ℕ) (m : Memory) : Prop where
  params : Params m d b Q
  best : Best lo m
  filled : Filled T d k m

theorem Params.frame {E : Finset ℕ} (p : Params m d b Q) (fr : SameOutside E m u)
    (hp : 210 ∉ E) (hn : 217 ∉ E) (hd : 218 ∉ E) (ho : 222 ∉ E) : Params u d b Q :=
  ⟨(fr _ hp).trans p.precision, (fr _ hn).trans p.scaleNum,
    (fr _ hd).trans p.scaleDen, (fr _ ho).trans p.destination⟩

theorem fill_stable (T : Suffix.Table N) (high : 257 < d) (b : ℕ) (lo Q : Fraction) :
    Stable (FillInv T d b lo Q) := by
  intro k m u f inv
  refine ⟨inv.params.frame f (by simp) (by simp) (by simp) (by simp),
    ⟨(f 215 (by simp)).trans inv.best.num, (f 216 (by simp)).trans inv.best.den⟩, ?_⟩
  exact fun i hi => (f _ (by rw [mem_walkWrites]; omega)).trans (inv.filled i hi)

theorem Layout.preserves (s : Layout W a d N) : Preserves a N (stepWrites d N) := by
  have lo := s.high
  have hd := s.dst
  have sep := s.separated
  unfold apart at sep
  constructor
  · rw [mem_stepWrites]; omega
  · rw [mem_stepWrites]; omega
  · intro k left right
    rw [mem_stepWrites]; omega
  · intro k left right
    rw [mem_stepWrites]; omega

theorem Filled.after_row (prev : Filled T d k m) (high : 257 < d)
    (fr : SameOutside rowWrites m u) : Filled T d k u := by
  intro i hi
  refine (fr _ ?_).trans (prev i hi)
  simp only [IntegerTable.rowWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    GaussRAM.mem_writes]
  omega

/-- The actual store target is the next free index. Already written cells
are preserved by this store as well as by the row computation. -/
theorem publish_run (s : Layout W a d N) (i : Fin N)
    (dest : m 222 = (d : ℤ)) (idx : m 33 = (i.val : ℤ)) (prev : Filled T d i.val m)
    (value : m 20 = (lookup T i : ℤ)) (wide : bits (m 20) ≤ (W.env 0).width) :
    Runs W publish m 2 (stepWrites d N) (Filled T d (i.val+1)) := by
  have top := s.writeEnd
  have low := s.dst
  have room := s.toSegment.room
  have addr := Build.add_run (m := m) r[21] r[222] r[33] room (E := stepWrites d N)
    (by simp) (by rw [show r[222].val = 222 from rfl, dest]; exact address_word (by omega))
    (by rw [show r[33].val = 33 from rfl, idx]; exact address_word (by omega))
  change Build.Trace W _ _ _ (m.update 21 (m 222 + m 33)) 1 at addr
  rw [dest, idx, ← Nat.cast_add] at addr
  let y := m.update 21 ((d+i.val : ℕ) : ℤ)
  have same : y 20 = m 20 := by simp [y, Finsupp.update_apply]
  have write := Build.store_run (m := y) r[21] r[20] (d+i.val) room (E := stepWrites d N)
    (by rw [mem_stepWrites]; omega) (by simp [y]) (by omega) (same ▸ wide)
  change Build.Trace W _ _ _ (y.update (d+i.val) (y 20)) 1 at write
  rw [same] at write
  have tr := addr.seq write
  refine ⟨_, _, tr.steps, le_rfl, ?_, tr.frame, tr.writes⟩
  intro l hl
  by_cases eq : l.val = i.val
  · rw [Fin.ext eq]
    simpa using value
  · have lt : l.val < i.val := by omega
    simp [y, Finsupp.update_apply, eq, show d+l.val ≠ 21 by omega, prev l lt]

theorem FillInv.step (high : 257 < d) (inv : FillInv T d b lo Q k m)
    (f : SameOutside (stepWrites d N) m u) (stored : Filled T d (k+1) u) :
    FillInv T d b lo Q (k+1) u := by
  have keep (r : ℕ) (l : 215 ≤ r) (h : r ≤ 222) : r ∉ stepWrites d N := by
    rw [mem_stepWrites]
    omega
  exact ⟨inv.params.frame f (by rw [mem_stepWrites]; omega)
      (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
      (keep _ (by decide) le_rfl),
    ⟨(f _ (keep _ le_rfl (by decide))).trans inv.best.num,
      (f _ (keep _ (by decide) (by decide))).trans inv.best.den⟩, stored⟩

#print axioms weightStep
#print axioms publish_run

end CVPRelease.WeighAll
