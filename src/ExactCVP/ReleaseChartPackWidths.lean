import ExactCVP.ReleaseChartPackIdentity

/-! # Relating the meters to flat input and output words -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open CacheRAM (targets diagonals predecessors denominator cells)

theorem cacheBits_le {l w : ℕ} {B : Cache l} (h : Small B w) : cacheBits B ≤ 2*w := by
  rw [two_mul,cacheBits]
  simp only [ScalarBounds.bits_eq_size]
  refine Nat.add_le_add h.scale (VarianceRAM.maximum_le.mpr (fun i => ?_))
  exact max_le (max_le (h.before i) (h.target i)) (VarianceRAM.maximum_le.mpr (h.entry i))

/-- In particular a caller can use the flat bit guarantee of CacheRAM.materialize. -/
theorem cache_meter {g l w : ℕ} {B : Cache l} (h : CacheRAM.Materialized g B s)
    (b : Edge.RegionFits s g (cells l) w) : cacheBits B ≤ 2*w := by
  apply cacheBits_le
  have atSlot (i : ℕ) (lo : g ≤ i) (hi : i ≤ denominator g l) : bits (s i) ≤ w := by
    rw [← Nat.add_sub_of_le lo]
    apply b
    unfold denominator predecessors diagonals targets at hi
    unfold cells
    omega
  constructor
  · rw [← h.den]
    exact atSlot _ (by unfold denominator predecessors diagonals targets; omega) le_rfl
  · intro i
    rw [← h.prev i]
    apply atSlot <;> simp only [denominator,predecessors,diagonals,targets] <;> omega
  · intro i
    rw [← h.target i]
    apply atSlot <;> simp only [denominator,predecessors,diagonals,targets] <;> omega
  · intro i j
    rw [← h.entries i j]
    have := Edge.flat_bound i j
    apply atSlot
    · omega
    · unfold denominator predecessors diagonals targets; omega

theorem Output.line (o : Output a C s) (k : ℕ) (hk : k < c*(15*d+r)) :
    bits (s (a.F+k)) ≤ cacheBits C := by
  let i : Fin (c*(15*d+r)) := ⟨k,hk⟩
  have words := Edge.tableAt_iff_words.mpr o.lines i.divNat i.modNat
  rw [Nat.add_assoc,Edge.flat_index] at words
  change bits (s (a.F+i.val)) ≤ _
  rw [words]
  exact (small C).entry _ _

theorem Output.pair (o : Output a C s) (k : ℕ) (hk : k < 2*c) :
    bits (s (a.pairs+k)) ≤ 4*a.H C+1 := by
  let i : Fin c := ⟨k/2,by omega⟩
  have ix : i.val = k/2 := rfl
  have word : WordsAt s (a.pairs+2*i.val) (qw ((a.fields C).q i)) := o.scan.pairs i
  obtain ⟨num,den,_⟩ := (wordsAt_cons.mp word).imp_right wordsAt_cons.mp
  obtain ⟨bn,bd⟩ := ScalarBounds.ratBits_le.mp (o.bounds.2.1 i)
  rcases show k = 2*i.val ∨ k = 2*i.val+1 by omega with h | h
  · rw [h,num]
    exact bn
  · rw [h,← Nat.add_assoc,den]
    exact bd

theorem Output.region (o : Output a C s) :
    Edge.RegionFits s a.F (c*(15*d+r)+4*c) (4*a.H C+1) := by
  have b : cacheBits C ≤ 4*a.H C+1 := by unfold Plan.H; omega
  intro k hk
  by_cases l : k < c*(15*d+r)
  · exact (o.line k l).trans b
  have top : a.F+k < a.next := by rw [a.next_eq]; omega
  have ge : a.target ≤ a.F+k := by unfold Plan.target; omega
  by_cases t : a.F+k < a.delta
  · let i : Fin c := ⟨a.F+k-a.target,by unfold Plan.delta at t; omega⟩
    rw [show a.F+k = a.target+i.val from (Nat.add_sub_of_le ge).symm,
      Edge.rowAt_iff_words.mpr o.targets i]
    exact ((small C).target _).trans b
  by_cases d : a.F+k < a.pairs
  · let i : Fin c := ⟨a.F+k-a.delta,by unfold Plan.pairs at d; omega⟩
    have read : s (a.delta+i.val) = (a.fields C).delta i := o.scan.input.deltas i
    rw [show a.F+k = a.delta+i.val from (Nat.add_sub_of_le (le_of_not_gt t)).symm,read]
    exact (((a.fields C).fits.mp o.fit).2.2 i).2.2.trans (by omega)
  rw [show a.F+k = a.pairs+(a.F+k-a.pairs) from (Nat.add_sub_of_le (le_of_not_gt d)).symm]
  exact o.pair _ (by unfold Plan.next at top; omega)

theorem Output.cache_scales (o : Output a C s) :
    s 204 = a.Q.num ∧ s 205 = (a.Q.den : ℤ) ∧ s 203 = C.denominator ∧
    s 255 = ((a.nOrig^3 : ℕ) : ℤ) ∧ s 213 = ((c*a.stride C : ℕ) : ℤ) :=
  ⟨o.scan.input.num,o.scan.input.den,o.scan.input.scale,o.scan.input.prec,o.scan.total⟩

theorem Plan.positive (a : Plan d r c) (hn : 0 < a.num) (hd : 0 < a.den) :
    0 < a.Q := div_pos (Int.cast_pos.mpr hn) (Int.cast_pos.mpr hd)

#print axioms cache_meter
#print axioms Output.region

end CVPRelease.ChartPack
