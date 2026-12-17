import ExactCVP.ReleaseGroupBuildPlaced

/-!
# Paid continuation into GroupSlice

The main build needs no index. This optional caller additionally takes a
group number in 209 and places three extraction destinations at the returned
next-free address. Register 249 then advances over their full capacities.
-/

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

open RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {j g : ℕ}

/-- Fresh space starts at the pointer computed by the build itself. -/
def Plan.dest (l : Plan) (r m : ℕ) : GroupSlice.Destinations :=
  ⟨l.next, l.next+r*m, l.next+r*m+r*m⟩

def Plan.slice (l : Plan) (r m : ℕ) :=
  GroupSlice.connect l.left l.sorted l.desc (l.dest r m)

def sliceWindow (x : Sources) (u r v m n w : ℕ) : Window :=
  ⟨258, max ((plan x r v m n).next + sliceSpace r m) v, width u r n w, by decide⟩

theorem slice_room (x : Sources) (u r v m n w : ℕ) :
    Room (sliceWindow x u r v m n w) x u r v m n w :=
  ⟨max_le_max (Nat.le_add_right ..) le_rfl, le_rfl⟩

theorem slice_width (q : Room W x u r v m n w) :
    GroupSlice.width u n w ≤ (W.env 0).width := by
  have old := q.wide
  have small : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [GroupSlice.width_eq, MatVec.sumWidth]
  rw [width_eq] at old
  simp only [Window.env]
  omega

theorem slice_layout (b : Space x u r v m n) (small : g ≤ r)
    (endpt : (plan x r v m n).next + sliceSpace r m ≤ W.hi) :
    GroupSlice.Layout W ((plan x r v m n).slice r m) r g m r := by
  have := b.start
  have := b.ids.high
  have := b.ids.bound
  simp only [plan, sliceSpace] at endpt
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩,
    ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [GroupSlice.sources, GroupSlice.outputs, Plan.slice, GroupSlice.connect, Plan.dest,
        plan, Finset.mem_union, mem_rg] at hi hj
      omega
    | simp only [Plan.slice, GroupSlice.connect, Plan.dest, plan]
      omega

/-- Allocate r rows of each kind. Neither the group count nor a
descriptor offset or selected length is used in this arithmetic. -/
def sliceOps : Ops :=
  [.const r[231] 0,
   .add r[231] r[249] r[231],
   .mul r[234] r[221] r[210],
   .add r[232] r[231] r[234],
   .add r[233] r[232] r[234],
   .add r[234] r[221] r[221],
   .add r[249] r[233] r[234]]

def sliceRegs : Finset ℕ := {231,232,233,234,249}

def takeText : Text := .seq (block sliceOps) GroupSlice.groupSlice
def buildAndSlice : Text := .seq buildText takeText

theorem combined_clean : coinFree (lowered buildAndSlice) = true :=
  coinFree_seq build_clean (coinFree_seq rfl GroupSlice.groupSlice_clean)

theorem combined_size : (lowered buildAndSlice).size = 523 := rfl

theorem slice_keeps (l : Plan) : KeepsRows l sliceRegs := by
  constructor <;> intro i lo hi hit <;>
    simp only [sliceRegs, Finset.mem_insert, Finset.mem_singleton] at hit <;> omega

theorem slice_setup (b : Space x u r v m n)
    (endpt : (plan x r v m n).next + sliceSpace r m ≤ W.hi)
    (d : Built (plan x r v m n) C A Y h p s) (index : s 209 = (j : ℤ)) :
    let l := plan x r v m n
    ∃ z, ExactRun W (block sliceOps) s z 7 sliceRegs ∧
      GroupSlice.Request (l.dest r m) j z ∧ z 249 = ((l.next+sliceSpace r m : ℕ) : ℤ) := by
  let l := plan x r v m n
  have rows := d.material.material.input.args.count
  have dim := d.material.original.num
  have addr : s 249 = (l.next : ℤ) := d.next
  have safe : safeBlock W sliceOps s := by
    have := b.start
    have := b.first.bound
    have start : x.d ≤ l.next := by rw [show l.next = x.d + space r v m n from plan_end ..]; omega
    have room : l.next + (r*m + r*m + r*2) ≤ W.hi := endpt
    have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
    simp [sliceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rows, dim, addr, zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add]
    repeat' apply And.intro
    all_goals first | apply address_word; omega | omega
  have wr : writesIn sliceRegs sliceOps s := by
    simp [sliceOps, writesIn, Named.Op.lower, writeAddress, sliceRegs]
  change ∃ z, _ ∧ GroupSlice.Request (l.dest r m) j z ∧ z 249 = ((l.next+sliceSpace r m : ℕ) : ℤ)
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [sliceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rows, dim, addr,
      index, Plan.dest, sliceSpace, mul_two, add_assoc]

#print axioms sliceOps
#print axioms takeText
#print axioms buildAndSlice
#print axioms combined_clean
#print axioms combined_size
#print axioms slice_layout
#print axioms slice_setup

end CVPRelease.GroupBuild
