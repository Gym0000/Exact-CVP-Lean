import ExactCVP.ReleasePickRowPrepared

/-! Joint satisfiability of the physical entry conditions over arbitrary dirty memory.
These are memory witnesses for the caller, outside the charged leaf code. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)
variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

def packed (n k N : ℕ) : Bases :=
  let vec := 258
  let rows := vec+n
  let qs := rows+k*(2+2*n)
  let sums := qs+2*k
  let table := sums+N
  ⟨sums,table,table+N*(n-k),vec,rows,qs⟩

theorem packed_separate (x : Leaf d r D k) :
    Separated x (packed (15*d+r) k x.xs.length) := by
  constructor
  all_goals simp only [packed]
  all_goals first | omega | (apply apart_disjoint; unfold apart; omega)

private theorem put_words (dirty : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ m, WordsAt m base xs ∧ SameOutside (rg base xs.length) dirty m := by
  induction xs generalizing base with
  | nil => exact ⟨dirty,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons v xs ih =>
    obtain ⟨u, data, fr⟩ := ih (base+1)
    refine ⟨u.update base v, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show base+1+i.val ≠ base by omega)]
      exact data i
    · intro j hj
      rw [mem_rg, List.length_cons] at hj
      rw [Finsupp.update_apply, ite_eq_right (show j ≠ base by omega)]
      exact fr j (by rw [mem_rg]; omega)

/-- Only these low registers must be installed before entry. -/
def registers := rg 210 5 ∪ {217} ∪ rg 248 5 ∪ rg 254 2

private theorem low_words (dirty : Memory) (x : Leaf d r D k) (a : Bases) :
    ∃ m, WordsAt m 210 [a.sums,x.xs.length,(x.p+2 : ℕ),a.src,0] ∧
      m 217 = (a.table : ℤ) ∧ WordsAt m 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs] ∧
      WordsAt m 254 [tapeBound x.w x.p,x.p] ∧ SameOutside registers dirty m := by
  obtain ⟨v,hv,f⟩ := put_words dirty 210 [a.sums,x.xs.length,(x.p+2 : ℕ),a.src,0]
  obtain ⟨w,hw,g⟩ := put_words (v.update 217 a.table) 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs]
  obtain ⟨m,hm,q⟩ := put_words w 254 [tapeBound x.w x.p,x.p]
  have mid := SameOutside.update_singleton v 217 (a.table : ℤ)
  have keep := (mid.union_trans g).union_trans q
  refine ⟨m,wordsAt_frame hv keep ?_,?_,wordsAt_frame hw q ?_,hm,((f.union_trans mid).union_trans g).union_trans q⟩
  · apply Finset.disjoint_left.mpr
    intro j hj h
    simp only [mem_rg, List.length_cons, List.length_nil, Finset.mem_union, Finset.mem_singleton] at hj h
    omega
  · rw [q 217 (by rw [mem_rg]; omega), g 217 (by rw [mem_rg]; omega)]
    simp
  · exact apart_disjoint (by simp [apart])

theorem packed_input (x : Leaf d r D k) (dirty : Memory) :
    let a := packed (15*d+r) k x.xs.length
    ∃ m, Input x a m ∧
      (∀ l, l < a.rows → l ∉ registers → m l = dirty l) ∧
      (∀ j : Fin (15*d+r), m (a.vec+j.val) = dirty (a.vec+j.val)) ∧
      ∀ l, a.src+x.length ≤ l → m l = dirty l := by
  intro a
  let sums := fun i => (Weights.cumulative (Suffix.lookup x.tab) i : ℤ)
  let tags := fun i => Pilot.B.tag (x.tape i)
  let payload := x.problem.rows ++ (x.problem.widths ++
    (vw sums ++ (x.xs.flatMap vw ++ vw tags)))
  obtain ⟨v,pick,ptr,rev,tail,low⟩ := low_words dirty x a
  obtain ⟨m,all,fr⟩ := put_words v a.rows payload
  have len : a.rows + payload.length = a.src + x.length := by
    simp only [payload, List.length_append, x.problem.rows_length, x.problem.widths_length,
      show (vw sums).length = x.xs.length from List.length_ofFn,
      flat_length, show (vw tags).length = x.length from List.length_ofFn, a, packed]
    omega
  simp only [payload, ReverseRAM.array_append, x.problem.rows_length, x.problem.widths_length,
    show (vw sums).length = x.xs.length from List.length_ofFn, flat_length] at all
  obtain ⟨rows,widths,cum,records,tape⟩ := all
  have old (l : ℕ) (hl : l < a.rows) (off : l ∉ registers) : m l = dirty l :=
    (fr l (by rw [mem_rg]; omega)).trans (low l off)
  have room : 258 ≤ a.rows := Nat.le_add_right ..
  have before {base : ℕ} {xs : List ℤ} (h : WordsAt v base xs) (endOK : base+xs.length ≤ 258) :
      WordsAt m base xs := wordsAt_frame h fr (apart_disjoint (by unfold apart; omega))
  have h : Input x a m := by
    apply input_iff.mpr
    refine ⟨⟨before pick (by simp), (fr 217 (by rw [mem_rg]; omega)).trans ptr,
      before rev (by simp), before tail (by simp), (cumulative_iff _).mpr ?_,
      records,rows,widths⟩, Draw.tagged_ofFn_iff.mpr ?_⟩
    · exact CenterRAM.coord_fields.mp cum
    · exact CenterRAM.coord_fields.mp tape
  refine ⟨m,h,old,fun j => old _ ?_ ?_,fun l hl => ?_⟩
  · exact Nat.add_lt_add_left j.isLt _
  · simp only [registers, Finset.mem_union, Finset.mem_singleton, mem_rg, a, packed]
    omega
  · apply (fr l (by rw [mem_rg]; omega)).trans
    apply low
    simp only [registers, Finset.mem_union, Finset.mem_singleton, mem_rg]
    omega

end CVPRelease.PickRow
