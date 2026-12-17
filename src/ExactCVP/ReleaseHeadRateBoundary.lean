import ExactCVP.ReleaseHeadRatePacked

/-! # Boundary checks at the actual producer interface -/

namespace CVPRelease.HeadRate.Boundary

open ForestLoop (Batch)
open FreshForest (pre job)
open TreeHead.Boundary (counters empty empty_valid empty_count flat flat_mass mixed unit_valid
  left right different_words initial)
open EndLeaf.Boundary (host host_at three)
open CVP.BinaryFiber (Maps)
open LinftySVP.Algorithm (Program Memory)

def batch (d r k : ℕ) : Batch := ⟨d,r,0,k,73,3,259⟩

theorem lengths (pc : ℕ) :
    (pre false pc).length = 165 ∧ (pre true pc).length = 308 :=
  ⟨TreeHead.image_length pc,TreeHead.Cached.image_length pc⟩

/-- The empty chart has width zero. The nonempty list still has a
ticket, so the pointer advances despite k and n both being zero. -/
theorem empty_case (pc : ℕ) :
    let t := batch 0 0 0
    let a := packed false t (counters 0) empty 258
    let J := job false t a empty pc empty.M
    TreeHead.Cached.cacheBits empty = 0 ∧ J.Y = 0 ∧ J.dst = 280 ∧ J.stop = J.dst ∧
    Limits t a J (scalar (inputSize a empty pc)) := by
  intro t a J
  have old : Before a := by constructor <;> unfold a <;> decide
  have h := from_input (t := t) empty_valid.full empty_valid.positive old pc false
  have src : (FreshForest.tables false t a 0).free = 265 := by unfold t a; decide
  have z := h.keys empty.M
  refine ⟨?_,?_,?_,z.stop.trans (Nat.add_zero _),z⟩
  · simp [TreeHead.Cached.cacheBits]
  · change EndLeaf.childWidth empty.base = 0
    exact Nat.eq_zero_of_le_zero (child_iff.mpr fun _ j => Fin.elim0 j)
  · change (FreshForest.tables false t a 0).free + empty.reader.count + 0 = 280
    rw [src,empty_count]

/-- A real 15 by 1 draw at cut zero. The bit parameter increases by
one per doubling of the mark count, while storage doubles its row term. -/
theorem exponential (u pc : ℕ) :
    let t := batch 1 1 (2^u)
    let a := packed false t (counters (2^u)) flat 258
    siteSize a pc = u+32+pc.size ∧
    Uniform t a flat pc false (scalar (readerSize flat + (u+32+pc.size))) ∧
      ∀ M, (job false t a flat pc M).dst = 608 ∧
        (job false t a flat pc M).stop = 608 + 2^u*16 := by
  intro t a
  have h : siteSize a pc = u+32+pc.size := by
    change 0 + ScalarBounds.bits (2^u) + ScalarBounds.bits 275 + ScalarBounds.bits 73 +
      ScalarBounds.bits 11 + ScalarBounds.bits 259 + ScalarBounds.bits 3 +
      ScalarBounds.bits pc = _
    rw [ScalarBounds.bits_eq_size, Nat.size_pow,ScalarBounds.bits_eq_size pc]
    change 0+(u+1)+9+7+4+9+2+pc.size = _
    omega
  have ok := unit_valid (by decide : 0 ≤ 16)
  have old : Before a := by
    change Before (TreeHead.packed (counters (2^u)) flat 258 0)
    exact ⟨(by decide : 258 ≤ 275),(by decide : 259 ≤ 275),le_refl 275,le_refl 275⟩
  refine ⟨h,?_,?_⟩
  · rw [← h]
    exact from_input ok.full ok.positive old pc false
  · intro M
    have count : flat.reader.count = 15 := by
      rw [LeafPorts.count_eq,flat_mass,zero_mul,add_zero]
      change (1^3+2) * Nat.clog 2 32 = 15
      decide
    have dst : (job false t a flat pc M).dst = 608 := by
      have e : overhead false t flat = 333 :=
        (congrArg (fun n => arrays false t.d t.r 0 + n + t.n) count).trans
          (by decide : arrays false 1 1 0 + 15 + 16 = 333)
      exact (allocation (t := t) false a flat pc M).2.2.2.1.trans
        ((congrArg (a.p + ·) e).trans rfl)
    exact ⟨dst,congrArg (· + 2^u*16) dst⟩

/-- The positive cut and signed three-child input use the direct
image when d = 0. The tape count survives a change of level. -/
theorem zero_left (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let t := batch 0 3 2
    let q := {three with J := 1}
    let a := packed false t (counters 2) q 258
    let U := scalar (packedSize t (counters 2) q 258 pc)
    q.reader.count = 582680415480 ∧
    ∃ m fuel price E μ, Placed false t a q (host pc TreeHead.text tail)
      (initial m pc clock peak) U fuel price E μ := by
  intro t q a U
  have ok : TreeHead.Valid (counters 2) q :=
    ⟨rfl,LeafPorts.Boundary.three_full,show 0 < three.Q by decide,show 0 < three.nOrig by decide⟩
  have count : q.reader.count = three.reader.count := (aux_mark (r := 3) q).trans (aux_mark three).symm
  obtain ⟨m,_,_,run⟩ := packed_run (t := t) (mode := false) (base := 258) ok (by decide)
    (.inr (.inr (.inl rfl))) old pc clock peak (host_at pc TreeHead.text tail)
  exact ⟨count.trans LeafPorts.Boundary.three_count,m,run⟩

/-- The other empty rectangle still has a positive cut and 15 columns. -/
theorem zero_right (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let t := batch 1 0 2
    let q := TreeHead.reader (d := 1) (r := 0) (D := 15) (c := 1)
      1 (by decide) (fun _ => 0) 1 1 0 0 [fun _ => -1] (by decide)
    let a := packed false t (counters 2) q 258
    let U := scalar (packedSize t (counters 2) q 258 pc)
    ∃ m fuel price E μ, Placed false t a q (host pc TreeHead.text tail)
      (initial m pc clock peak) U fuel price E μ := by
  intro t q a U
  have ok : TreeHead.Valid (counters 2) q := by
    refine ⟨rfl,?_,show (0:ℚ) < 1 from zero_lt_one,by decide⟩
    apply Matrix.linearIndependent_cols_of_det_ne_zero
    change (1 : Matrix (Fin 15) (Fin 15) ℚ).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  obtain ⟨m,_,_,run⟩ := packed_run (t := t) (mode := false) (base := 258) ok (by decide)
    (.inr (.inr (.inr rfl))) old pc clock peak (host_at pc TreeHead.text tail)
  exact ⟨m,run⟩

theorem cached_rows {a : TreeHead.Args} {pc : ℕ} {M : Maps 15 1}
    {z : LinftySVP.Algorithm.Memory}
    (h : (job true (batch 1 1 2) a mixed pc M).Input z) :
    RSA.RAM.Lib.WordsAt z (a.draw 1 1).next (TreeHead.keyed mixed M).base.leaf.problem.rows :=
  h.leaf.arrays.rows

/-- The two paths really write different rational fields at 627 or
628, and share the polynomial computed before either matrix is drawn. -/
theorem cached (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let t := batch 1 1 2
    let a := packed true t (counters 2) mixed 258
    let U := scalar (packedSize t (counters 2) mixed 258 pc)
    ∃ m fuel price E μ, Placed true t a mixed (host pc TreeHead.Cached.text tail)
      (initial m pc clock peak) U fuel price E μ ∧
      ∃ v z j l, Flow.Exit.mk left v j ∈ μ.support ∧ Flow.Exit.mk right z l ∈ μ.support ∧
        (z.mem 627 ≠ v.mem 627 ∨ z.mem 628 ≠ v.mem 628) ∧
        v.mem 629 = old 629 ∧ z.mem 629 = old 629 ∧ j ≤ U ∧ l ≤ U := by
  intro t a U
  have ok : TreeHead.Valid (counters 2) mixed := unit_valid _
  obtain ⟨m,e,dirty,f,g,E,μ,h⟩ := packed_run (t := t) (mode := true) (base := 258) ok
    (by decide) (.inl rfl) old pc clock peak (host_at pc TreeHead.Cached.text tail)
  obtain ⟨v,j,hv,_,hj,_,_,_,iv,_⟩ := h.all left
  obtain ⟨z,l,hz,_,hl,_,_,_,iz,_⟩ := h.all right
  have untouched : m 629 = old 629 := dirty _ (by rw [TreeHead.mem_registers]; decide)
    (.inr (by decide))
  have hi : (FreshForest.tables true t a 1).free ≤ 629 := TreeHead.Boundary.offsets.2.2.2.2.le
  have diff := different_words (cached_rows iz) (cached_rows iv)
  have next : (a.draw 1 1).next = 595 := TreeHead.Boundary.offsets.2.2.2.1
  change (z.mem ((a.draw 1 1).next+32) ≠ v.mem ((a.draw 1 1).next+32) ∨
    z.mem ((a.draw 1 1).next+33) ≠ v.mem ((a.draw 1 1).next+33)) at diff
  rw [next] at diff
  exact ⟨m,f,g,E,μ,h,v,z,j,l,hv,hz,diff,
    ((h.stage.post _ hv).1.tail 629 hi).trans untouched,
    ((h.stage.post _ hz).1.tail 629 hi).trans untouched,hj,hl⟩

#print axioms batch
#print axioms lengths
#print axioms empty_case
#print axioms exponential
#print axioms zero_left
#print axioms zero_right
#print axioms cached_rows
#print axioms cached

end CVPRelease.HeadRate.Boundary
