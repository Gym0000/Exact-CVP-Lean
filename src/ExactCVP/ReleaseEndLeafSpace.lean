import ExactCVP.ReleaseEndLeafChanged

/-! # Sparse peak, including all overwritten scratch and intermediate products -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run space deterministicState
  bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open PickRow (Prepared Bases)
open Chunks (Access indirect)
open GaussRAM (PriceTrace relocate)

/-- The bank portion of the declared frame, including compiler control. -/
def bankCells := rg 20 12 ∪ {33,36,37,40,47,48} ∪ rg 200 5 ∪ rg 210 7 ∪
  rg 220 6 ∪ rg 230 7 ∪ rg 240 8 ∪ {249,251,253,256}

theorem bank_card : bankCells.card = 55 := by
  let extra : Finset ℕ := {204,213,214,215,216,253}
  have eq : bankCells = ReverseRAM.bankWrites ∪ extra := by
    ext i
    simp only [bankCells,extra,ReverseRAM.bankWrites,CenterRAM.callWrites,CenterRAM.mem_writes,
      ScalarLoop.mem_writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg]
    omega
  have sep : Disjoint ReverseRAM.bankWrites extra := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    simp only [extra,ReverseRAM.bankWrites,CenterRAM.callWrites,CenterRAM.mem_writes,
      ScalarLoop.mem_writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi hit
    omega
  rw [eq,Finset.card_union_of_disjoint sep,ReverseRAM.bank_card]
  decide

theorem bank_low {l : ℕ} (h : l ∈ bankCells) : l ≤ 256 := by
  simp only [bankCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg] at h
  omega

theorem bank_eq :
    insert 253 PickTicket.writes ∪ ReverseRAM.bankWrites ∪ (regs ∪ MatVec.scratch) = bankCells := by
  ext l
  simp only [bankCells, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    PickTicket.mem_writes, ReverseRAM.bankWrites, CenterRAM.callWrites, CenterRAM.mem_writes,
    ScalarLoop.mem_writes, regs, MatVec.mem_scratch]
  omega

theorem writes_eq {n k : ℕ} (hk : k ≤ n) (a : Bases) (dst : ℕ) :
    writes a dst n k = bankCells ∪ (rg a.vec n ∪ rg dst n) := by
  rw [← bank_eq]
  have split : rg a.vec n = rg a.vec k ∪ rg (a.vec+k) (n-k) := by
    rw [← rg_split,Nat.add_sub_of_le hk]
  rw [split]
  unfold writes PickRow.joinedWrites PickRow.writes ReverseRAM.writes tailWrites MatVec.writes
  ac_rfl

variable {d r D k H Y p dst rev : ℕ} {c : Prepared d r D k} {a : Bases}
    {s y z u v : State} {P : Program} {W : Window} {t : Text}
    {E : Finset ℕ} {count limit price A B : ℕ}

theorem Layout.card (b : Layout c a p dst) :
    (writes a dst (15*d+r) k).card = 55 + 2*(15*d+r) := by
  have tmp := b.reader.vecHigh
  have out : 256 < dst := b.output.vecHigh
  have sep : Disjoint bankCells (rg a.vec (15*d+r) ∪ rg dst (15*d+r)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    have := bank_low hi
    simp only [Finset.mem_union,mem_rg] at hit
    omega
  rw [writes_eq c.hk,Finset.card_union_of_disjoint sep,Finset.card_union_of_disjoint b.tmpOut,
    bank_card]
  simp [rg,two_mul]

theorem Layout.inside (b : Layout c a p dst) (H Y : ℕ)
    (l : ℕ) (hit : l ∈ writes a dst (15*d+r) k) : l < (window c a p dst H Y).hi := by
  rw [writes_eq c.hk,Finset.mem_union,Finset.mem_union,mem_rg,mem_rg] at hit
  have lay := b.image H Y
  rcases hit with bank | tmp | out
  · exact (bank_low bank).trans_lt lay.room
  · exact tmp.2.trans_le lay.vectorEnd
  · exact out.2.trans_le lay.outputEnd

theorem sparse_peak (pay : PickRow.Charged W P t s v count limit price E)
    (changed : Changed P s count B) (address : ∀ l ∈ E, addressBits l ≤ A) :
    let extra := E.card * (A+B+1)
    ∀ j ≤ count, ∀ w ∈ (run P j s).support,
      space w.mem ≤ space s.mem + extra ∧
      w.peak ≤ max s.peak (space s.mem + extra) := by
  intro extra
  have bound (j : ℕ) (hj : j ≤ count) (w : State) (hw : w ∈ (run P j s).support) :
      space w.mem ≤ space s.mem + extra := by
    apply ShearRAM.sparse
    intro l
    by_cases hit : l ∈ E
    · exact (changed j hj w hw l).imp_right (fun width => ⟨hit,address l hit,width⟩)
    · exact .inl (pay.during hj hw l hit)
  obtain ⟨q,op,tr,meters⟩ := exact_meters pay
  intro j hj w hw
  refine ⟨bound j hj w hw,?_⟩
  rw [tr.path j hj,PMF.mem_support_pure_iff] at hw
  rw [hw,(meters j hj).2]
  apply max_le_max_left
  apply Finset.sup_le
  intro i hi
  rw [Finset.mem_range] at hi
  exact bound _ (Nat.le_trans (Nat.succ_le_of_lt hi) hj) _ (tr.support (by omega))

/-- Growth from only 55 bank cells and two n-word vectors. Each changed
word pays its address, magnitude bits and a sign, even after a multiply. -/
def spaceBudget (n R : ℕ) := (55+2*n)*(96*R+(2*(wordFactor * Nat.pow R 8)+1)+1)

theorem Execution.sparse (e : Execution P s y z u v c a p dst H Y rev)
    (b : Layout c a p dst) (hq : 0 < c.Q) (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H) :
    let R := size c a p dst s.pc H Y
    let B := 2*(wordFactor * R^8)+1
    let extra := spaceBudget (15*d+r) R
    ∀ j ≤ fuel c rev, ∀ w ∈ (run P j s).support,
      (∀ i, w.mem i = s.mem i ∨ bits (w.mem i) ≤ B) ∧
      space w.mem ≤ space s.mem + extra ∧
      w.peak ≤ max s.peak (space s.mem + extra) := by
  intro R B extra
  have fit := env_le hq fields a p dst s.pc Y (len := 524) (by decide)
  have changed : Changed P s (fuel c rev) B := by
    intro j hj w hw i
    exact (e.changed b hq hy j hj w hw i).imp_right
      (fun h => h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fit) _))
  have sizes' := sizes (baseBits a p dst s.pc) (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length)
    H Y (ShearRAM.shearBits c.J)
  have address (i : ℕ) (hit : i ∈ writes a dst (15*d+r) k) : addressBits i ≤ 96*R :=
    (Nat.size_le_size ((b.inside H Y i hit).le.trans (le_max_left ..))).trans
      ((address_le hq fields a p dst s.pc Y (len := 524) (by decide)).trans sizes'.address_le)
  have peak := sparse_peak e.paid changed address
  rw [b.card] at peak
  exact fun j hj w hw => ⟨changed j hj w hw,peak j hj w hw⟩

theorem Execution.peak (e : Execution P s y z u v c a p dst H Y rev)
    (b : Layout c a p dst) (hq : 0 < c.Q) (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H) :
    v.peak ≤ max s.peak (space s.mem + spaceBudget (15*d+r) (size c a p dst s.pc H Y)) :=
  (e.sparse b hq hy fields _ le_rfl v (by rw [e.paid.returned,PMF.mem_support_pure_iff])).2.2

#print axioms spaceBudget
#print axioms bank_eq
#print axioms writes_eq
#print axioms Layout.card
#print axioms sparse_peak
#print axioms Execution.sparse
#print axioms Execution.peak

end CVPRelease.EndLeaf
