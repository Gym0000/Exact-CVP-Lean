import ExactCVP.ReleaseGroupBuildCode

/-! # Instruction proofs for allocation and register transfer -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window}

structure RowPointers (l : Plan) (s : Memory) : Prop where
  plus : s 225 = (l.left.plus : ℤ)
  minus : s 226 = (l.left.minus : ℤ)
  label : s 227 = (l.left.label : ℤ)
  mid : s 229 = (l.left.mid : ℤ)
  delta : s 230 = (l.left.delta : ℤ)
  work : s 215 = (l.right.work : ℤ)
  out : s 219 = (l.right.out : ℤ)

theorem row_safe (b : Space x u r v m n) (q : Room W x u r v m n w)
    (d : Ports x u r v m n s) : safeBlock W rowOps s := by
  have hi := q.endpt
  simp only [plan] at hi
  have := b.start
  have := b.first.bound
  have := b.shift.bound
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  simp [rowOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, d.free, d.count, d.cols, d.num, zero]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  repeat' apply And.intro
  all_goals first | apply address_word; omega | omega

theorem row_exact (b : Space x u r v m n) (q : Room W x u r v m n w)
    (d : Ports x u r v m n s) :
    ∃ z, ExactRun W (block rowOps) s z 10 rowRegs ∧ RowPointers (plan x r v m n) z := by
  have wr : writesIn rowRegs rowOps s := by
    simp [rowOps, writesIn, Named.Op.lower, writeAddress, rowRegs]
  refine ⟨_, ExactRun.ofBlock _ (row_safe b q d) wr, ?_⟩
  constructor <;>
    simp [plan, rowOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      d.free, d.count, d.cols, d.num]

/-- All six sources of the second adapter survive both row calls. -/
structure ForOrder (l : Plan) (r v m n : ℕ) (s : Memory) : Prop where
  countY : s 220 = (v : ℤ)
  num : s 210 = (m : ℤ)
  out : s 219 = (l.right.out : ℤ)
  count : s 221 = (r : ℤ)
  label : s 227 = (l.left.label : ℤ)
  cols : s 211 = (n : ℤ)

theorem for_order {l : Plan} (a : LabelMaterial.Result l.left C A h p s)
    (y : OtherRows.Result l.right C Y h s) : ForOrder l r v m n s :=
  ⟨y.input.args.count, y.input.args.num, y.input.args.out, a.material.input.args.count,
    a.material.input.args.label, a.material.input.args.cols⟩

theorem order_safe (b : Space x u r v m n) (q : Room W x u r v m n w)
    (d : ForOrder (plan x r v m n) r v m n s) : safeBlock W orderOps s := by
  have hi := q.endpt
  simp only [plan] at hi
  have := b.start
  have := b.first.bound
  have := b.shift.bound
  have hv : v ≤ W.hi := (le_max_right ..).trans q.high
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  simp [orderOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, d.countY, d.out, d.label, d.count, d.cols, d.num, zero,
    plan]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  repeat' apply And.intro
  all_goals first | apply address_word; omega | omega

structure OrderPointers (l : Plan) (r n : ℕ) (s : Memory) : Prop where
  args : GroupSlice.OrderArgs l.left l.sorted l.tab l.stop l.desc r n s
  free : s 249 = (l.next : ℤ)

theorem order_exact (b : Space x u r v m n) (q : Room W x u r v m n w)
    (d : ForOrder (plan x r v m n) r v m n s) :
    ∃ z, ExactRun W (block orderOps) s z 11 orderRegs ∧
      OrderPointers (plan x r v m n) r n z := by
  have wr : writesIn orderRegs orderOps s := by
    simp [orderOps, writesIn, Named.Op.lower, writeAddress, orderRegs, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ (order_safe b q d) wr, ⟨?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [plan, orderOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      d.countY, d.out, d.label, d.count, d.cols, d.num]

#print axioms row_exact
#print axioms order_exact

end CVPRelease.GroupBuild
