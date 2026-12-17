import ExactCVP.ReleaseEndLeafSpace
import ExactCVP.ReleaseEndLeafConsumer

/-! # Storage across the random and deterministic parts of a fresh call -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open TapeRAM (tapeTicks tapeOut baseline)

variable {d r D k p dst H Y : ℕ} {q : Request d r D k} {a : Bases}
    {s v : State} {P : Program} {ret : Sample q → State} {rev : Sample q → ℕ}
    {m u : Memory}

/-- The only additional high interval on a fresh call is the source
tape itself. The caller can use this for any further projection data. -/
theorem fresh_high (fr : SameOutside (freshWrites q a dst) m u) {l : ℕ}
    (high : 256 < l) (away : l ∉ rg a.src q.reader.count)
    (tmp : l ∉ rg a.vec (15*d+r)) (out : l ∉ rg dst (15*d+r)) : u l = m l := by
  apply fr
  rw [freshWrites,Finset.mem_union,writes_eq q.hk,Finset.mem_union,Finset.mem_union]
  have low : l ∉ bankCells := fun hit => high.not_ge (bank_low hit)
  rintro (hit | bank | left | right)
  · rw [TapeRAM.tapeWrites,Finset.mem_union] at hit
    rcases hit with cells | source
    · simp only [TapeRAM.descriptors,TapeRAM.writerRegs,Finset.mem_union,
        Finset.mem_insert,Finset.mem_singleton] at cells
      omega
    · exact away source
  · exact low bank
  · exact tmp left
  · exact out right

theorem Protected.fresh {base : ℕ} {xs : List ℤ}
    (b : Protected a dst (15*d+r) base xs.length)
    (apart : Disjoint (rg a.src q.reader.count) (rg base xs.length))
    (fr : SameOutside (freshWrites q a dst) m u) (h : WordsAt m base xs) : WordsAt u base xs := by
  intro i
  have mem : base+i.val ∈ rg base xs.length := mem_rg.mpr ⟨by omega,by omega⟩
  exact (fresh_high fr (b.high.trans_le (Nat.le_add_right ..))
    (Finset.disjoint_right.mp apart mem) (Finset.disjoint_right.mp b.tmp mem)
    (Finset.disjoint_right.mp b.out mem)).trans (h i)

/-- A live high cache can coexist with an independently drawn tape.
This certificate needs no numerical bound on any untouched cache word. -/
theorem FreshExecution.cache {ptr : ShearRAM.Pointers} {C : LevelReuse.Cache (15*d+r)}
    (e : FreshExecution P s q a ptr.matrix dst H Y ret rev)
    (lines : Protected a dst (15*d+r) ptr.line ((15*d+r)*(15*d+r)))
    (targets : Protected a dst (15*d+r) ptr.target (15*d+r))
    (lineTape : Disjoint (rg a.src q.reader.count) (rg ptr.line ((15*d+r)*(15*d+r))))
    (targetTape : Disjoint (rg a.src q.reader.count) (rg ptr.target (15*d+r)))
    (cache : ShearRAM.CacheAt ptr C (Shear.T q.M q.J) s.mem)
    (t : Sample q) {j : ℕ} (hj : j ≤ fuel (q.withTape t) (rev t))
    (hv : v ∈ (run P j (tapeOut s t)).support) :
    ShearRAM.CacheAt ptr C (Shear.T q.M q.J) v.mem ∧
    PickRow.Shared (q.withTape t).leaf a v.mem ∧ Pilot.B.Tagged v.mem a.src (List.ofFn t) := by
  obtain ⟨_,_,resident,fr,_⟩ := e.during_leaf t hj hv
  have linesLen : (zm (m := 15*d+r) (d := 15*d+r) C.entries).length = (15*d+r)*(15*d+r) :=
    ShearRAM.matrix_length (Matrix.of C.entries)
  have targetsLen : (vw C.target).length = 15*d+r := List.length_ofFn
  rw [← linesLen] at lines lineTape
  have tgt : Protected a dst (15*d+r) ptr.target (vw C.target).length := by
    rw [targetsLen]
    exact targets
  rw [← targetsLen] at targetTape
  exact ⟨⟨lines.fresh lineTape fr cache.lines,tgt.fresh targetTape fr cache.targets,
    resident.matrix⟩,resident.shared,resident.tape⟩

/-- Charge the writer once, then use the much smaller sparse bound at
every instruction boundary of the deterministic part. -/
theorem FreshExecution.sparse (e : FreshExecution P s q a p dst H Y ret rev)
    (hq : 0 < q.Q) (hy : q.base.leaf.Small Y) (fields : PickRow.Chart q.base.leaf H)
    (t : Sample q) {j : ℕ} (hj : j ≤ fuel (q.withTape t) (rev t))
    (hv : v ∈ (run P j (tapeOut s t)).support) :
    let R := size q.base a p dst (s.pc+15) H Y
    let top := baseline s + 2*(drawCap q a p dst s.pc H).time + spaceBudget (15*d+r) R
    (∀ i, v.mem i = (tapeOut s t).mem i ∨ bits (v.mem i) ≤ 2*(wordFactor * R^8)+1) ∧
    space v.mem ≤ top ∧ v.peak ≤ top := by
  intro R top
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  obtain ⟨_,_,_,before,old⟩ := e.safe _ le_rfl _ (e.draw.call.physical (TapeRAM.tapeLaw_mem t))
  have data := leaf.sparse (e.layout.sample t) hq hy fields j hj v hv
  rw [e.draw.call.pc t] at data
  exact ⟨data.1,data.2.1.trans (Nat.add_le_add_right old _),
    data.2.2.trans (max_le (before.trans (Nat.le_add_right ..)) (Nat.add_le_add_right old _))⟩

#print axioms fresh_high
#print axioms Protected.fresh
#print axioms FreshExecution.cache
#print axioms FreshExecution.sparse

end CVPRelease.EndLeaf
