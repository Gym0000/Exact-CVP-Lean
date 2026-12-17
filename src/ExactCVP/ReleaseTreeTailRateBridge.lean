import ExactCVP.ReleaseTreeTailRateRates

/-!
# Interface to bounds on the tree head and signed leaf data

All allocator-dependent arguments are controlled here. In particular the
bound on the shared addresses is taken at the original base. No attempt
is made to fit a shared table below a fictitious cursor in the maximum.
-/

namespace CVPRelease.TreeTailRate

open ForestLoop (Batch)
open EndLeaf (Request)
open FreshForest (Ports args job tables reserve prepareTime)
open CVP.BinaryFiber (Maps)
open CVP.Parameters

variable {d r D c b w pc H L : ℕ} {mode : Bool} {t : Batch}
    {q : Request t.d t.r D c} {p : Ports} {f used left : ℕ}

def pointerCap (b : ℕ) := 4*b+12

theorem pointerCap_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n l => pointerCap (B n l)) 0 :=
  (LinkRate.scale_rate 4 h).add (LinkRate.const_rate 12)

structure PortBits (p : Ports) (b : ℕ) : Prop where
  sums : p.sums.size ≤ b
  table : p.table.size ≤ b
  rows : p.rows.size ≤ b
  qs : p.qs.size ≤ b

theorem ports_of_shared {m : LinftySVP.Algorithm.Memory}
    (s : FreshForest.Shared mode t p q m) (hb : t.base.size ≤ b) : PortBits p b :=
  ⟨(Nat.size_le_size (Nat.le_of_add_right_le s.fit.sums)).trans hb,
    (Nat.size_le_size (Nat.le_of_add_right_le s.fit.records)).trans hb,
    (Nat.size_le_size s.fit.rows).trans hb,
    (Nat.size_le_size (Nat.le_of_add_right_le s.fit.pairs)).trans hb⟩

/-- Raw numerical and binary bounds at the real head PC. -/
structure HeadWords (t : Batch) (q : Request t.d t.r D c) (a : TreeHead.Args) (pc w : ℕ) : Prop
    extends Counters a w where
  dim : t.n ≤ w
  tape : q.reader.count ≤ w
  arrivals : a.k.size ≤ w
  cursor : a.p.size ≤ w
  site : pc.size ≤ w
  sums : a.sums.size ≤ w
  table : a.table.size ≤ w
  rows : a.rows.size ≤ w
  qs : a.qs.size ≤ w

/-- Each physical address read by the leaf radius, including its relocated site. -/
structure Addresses (J : LeafBatch.Job d r D c) (w : ℕ) : Prop where
  sums : J.a.sums.size ≤ w
  table : J.a.table.size ≤ w
  src : J.a.src.size ≤ w
  vec : J.a.vec.size ≤ w
  rows : J.a.rows.size ≤ w
  qs : J.a.qs.size ≤ w
  site : (J.pc+28).size ≤ w
  matrix : J.p.size ≤ w
  dest : J.dst.size ≤ w

theorem Addresses.baseBits {J : LeafBatch.Job d r D c} (h : Addresses J w) :
    EndLeaf.baseBits J.a J.p J.dst (J.pc+28) ≤ 9*w := by
  simp only [EndLeaf.baseBits, PickRow.baseBits, ScalarBounds.bits_eq_size]
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  omega

theorem head_site_bits (hp : pc.size ≤ b) : (pc+87+2).size ≤ b+12 := by
  rw [Nat.add_assoc]
  exact offset_bits hp (by decide)

theorem head_words (h : BatchInputs t q b) (ports : PortBits p b) (hp : pc.size ≤ b)
    (box : InBox t q f used left) :
    HeadWords t q (args t p f used left) (pc+87+2) (pointerCap b) := by
  obtain ⟨hf,hu,hl⟩ := cursor_bits h box
  have g : b ≤ pointerCap b := by unfold pointerCap; omega
  refine ⟨⟨h.depth.trans g,h.quota.trans g,hu.trans ?_,h.base.trans g,hl.trans g⟩,
    h.dim.trans g,h.tape.trans g,h.arrivals.trans g,hf.trans ?_,(head_site_bits hp).trans ?_,
    ports.sums.trans g,ports.table.trans g,ports.rows.trans g,ports.qs.trans g⟩
  all_goals unfold pointerCap; omega

theorem addresses (h : BatchInputs t q b) (ports : PortBits p b) (hp : pc.size ≤ b)
    (box : InBox t q f used left) (mode : Bool) (M : Maps (15*t.d) t.r) :
    let a := args t p f used left
    Addresses (job mode t a q (pc+87+2) M) (pointerCap b) := by
  intro a
  let J := job mode t a q (pc+87+2) M
  let z := tables mode t a c
  obtain ⟨_,mat,dst,_,_⟩ := job_bits h box (head_site_bits hp) mode p M
  have le : 4*b+11 ≤ pointerCap b := Nat.le_succ _
  have hd : J.dst.size ≤ pointerCap b := dst.trans le
  have high {i : ℕ} (hi : i ≤ J.dst) : i.size ≤ pointerCap b :=
    (Nat.size_le_size hi).trans hd
  have endAt : J.dst = z.free + q.reader.count + t.n := rfl
  have next : (a.draw t.d t.r).next ≤ J.dst :=
    (FreshForest.free_bounds mode t a c).1.trans (by change z.free ≤ J.dst; rw [endAt]; omega)
  have shared : b ≤ pointerCap b := by unfold pointerCap; omega
  have sums : J.a.sums = p.sums := by cases mode <;> rfl
  have tab : J.a.table = p.table := by cases mode <;> rfl
  have qs : J.a.qs = p.qs := by cases mode <;> rfl
  have row : J.a.rows = p.rows ∨ J.a.rows = (a.draw t.d t.r).next := by
    cases mode
    · exact .inl rfl
    · exact .inr rfl
  change Addresses J _
  refine ⟨sums.symm ▸ ports.sums.trans shared, tab.symm ▸ ports.table.trans shared,
    high ?_,high ?_,?_,qs.symm ▸ ports.qs.trans shared,?_,mat.trans le,hd⟩
  · change z.free ≤ J.dst
    rw [endAt]
    omega
  · exact Nat.le_add_right ..
  · rcases row with e | e
    · rw [e]; exact ports.rows.trans shared
    · rw [e]; exact high next
  · change (pc+87+2+FreshForest.offset mode+35+28).size ≤ _
    simp only [Nat.add_assoc]
    exact (offset_bits hp (by cases mode <;> decide)).trans (by unfold pointerCap; omega)

/-- Use separate scalar lemmas for the head time and leaf widths directly.
All the index quantifiers in the forest price are discharged here. -/
theorem uniform_of_estimates (h : BatchInputs t q b) (ports : PortBits p b) (hp : pc.size ≤ b)
    (time : ∀ a, HeadWords t q a (pc+87+2) (pointerCap b) →
      prepareTime (t := t) mode a q (pc+87+2) ≤ H)
    (leaf : ∀ a, HeadWords t q a (pc+87+2) (pointerCap b) →
      ∀ M, let J := job mode t a q (pc+87+2) M
        Addresses J (pointerCap b) → J.R ≤ L ∧ J.W.width ≤ L) :
    UniformHead mode t q p (pc+87+2) H L := by
  intro i hi j hj k hk
  have box : InBox t q i j k := ⟨hi,hj,hk⟩
  have fields := head_words h ports hp box
  exact ⟨time _ fields,fun M => leaf _ fields M (addresses h ports hp box mode M)⟩

#print axioms pointerCap
#print axioms pointerCap_rate
#print axioms ports_of_shared
#print axioms Addresses.baseBits
#print axioms addresses
#print axioms uniform_of_estimates

end CVPRelease.TreeTailRate
