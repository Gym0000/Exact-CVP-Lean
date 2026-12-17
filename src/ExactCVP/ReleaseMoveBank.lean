import ExactCVP.ReleaseMoveStream
import ExactCVP.ReleaseMoveReserve
import ExactCVP.ReleaseSpillSandwich

/-!
# Saving the grid and the canonical score descriptors across the actual stream

The absolute save address is computed before the loop. The restore address
is obtained independently from the advanced output pointer. There is no
live register assumption across guest calls.
-/
namespace CVPRelease.MoveBank
open LinftySVP.Algorithm (Program State Memory WellFormed addressBits bits)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)
open CVP.Parameters (Cost Schedule hot)
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit)
open FlagImage (Local Stage)
open Spill (Reg)
open MoveReserve (record next slots)
open scoped RSA.Machine.Primitives

def before : Reg := ⟨106,by decide⟩
def after : Reg := ⟨104,by decide⟩
def saved : List Reg := [r[105],r[110],r[111],r[112],r[209],r[220],r[221],r[222],r[223],r[224],
  r[231],r[239],r[240],r[241],r[242],r[243],r[244],r[245],r[246],r[247],r[248],r[249],
  r[250],r[251],r[252],r[253],r[254],r[255]]

def tracked (j : ℕ) : Prop := j = 105 ∨ 110 ≤ j ∧ j ≤ 112 ∨ j = 209 ∨
  220 ≤ j ∧ j ≤ 224 ∨ j = 231 ∨ 239 ≤ j ∧ j ≤ 255

theorem members (r : Reg) : r ∈ saved ↔ tracked r.val := by
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,tracked]
  omega

theorem valid : Spill.Valid before saved ∧ Spill.Valid after saved := by
  have pair : saved.Nodup := by decide
  constructor <;> refine ⟨pair,?_⟩ <;> intro r hr <;> rw [members] at hr <;>
    simp only [before,after] <;> unfold tracked at hr <;> omega

def save := Spill.saveCode saved before
def restore := Spill.restoreCode saved after
theorem size : saved.length = slots := rfl
theorem save_size : save.length = 84 := (Spill.image_length ..).trans rfl
theorem restore_size : restore.length = 84 := (Spill.image_length ..).trans rfl

def program (S : Program) (pc : ℕ) :=
  save ++ (MoveStream.code (pc+84) S ++ restore)

theorem length (S : Program) (pc : ℕ) :
    (program S pc).length = 1012+16*S.length := by
  rw [program,List.length_append,List.length_append,save_size,restore_size,MoveStream.length]; omega

variable {H S : Program} {s a z : State} {b o m n h u k w g : ℕ} {e : ℤ}
  {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ} {c : Schedule}

def narrow (s : State) (w : ℕ) := ∀ j, tracked j → bits (s.mem j) ≤ w

def fee (o k n w : ℕ) := Spill.costBound slots w (addressBits (next o k n))

theorem localRun {d : Spill.Direction} {r : Reg}
    (q : Spill.Return H d r (record o k n) saved w s a) :
    Local H s a (fee o k n w) := by
  have le : 3*saved.length ≤ fee o k n w := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨⟨_,le,q.run_eq⟩,q.paid,q.live⟩

structure Input (b o u h k w : ℕ) (e : ℤ) (X : Mat m n) (s : State) : Prop where
  positive : 0 < k
  table : Edge.TableAt s.mem b X
  space : 258 ≤ b-1
  low : b + m*n ≤ o
  high : 258 ≤ o
  beforeOutput : b ≤ o
  args : MoveOne.Caller m b u o e s.mem
  init : MoveInit.Entry s.mem (next o k n) n h
  count : s.mem 105 = (k:ℤ)
  addr : s.mem 106 = (record o k n:ℤ)
  clean : Guest.Clean o s.mem
  small : narrow s w

theorem store (input : Input b o u h k w e X s) (live : s.halted = false)
    (site : Guest.Placed H s.pc save) :
    ∃ a, Spill.Return H .save before (record o k n) saved w s a ∧
      a.pc = s.pc+84 ∧ MoveOne.Entry (next o k n) b o u h e X a.mem ∧
      a.mem 105 = (k:ℤ) := by
  have high := input.high
  have upper := input.low
  have low := input.space
  have pos : 258 ≤ record o k n := high.trans (Nat.le_add_right ..)
  have bound : Spill.Fits .save (record o k n) saved s.mem w :=
    fun i hi => input.small _ ((members _).mp (List.getElem_mem hi))
  obtain ⟨a,q⟩ := Spill.placed valid.1 pos input.addr bound live site
  have old (j : ℕ) (hj : 258 ≤ j) (hj' : j < o) : a.mem j = s.mem j :=
    q.outside hj (.inl (hj'.trans_le (Nat.le_add_right ..)))
  have head := input.args.keep fun j lo hi => q.save_low (by omega)
    (by rw [show (Spill.scratch before).val = 20 from rfl];omega)
  have entry : MoveInit.Entry a.mem (next o k n) n h :=
    ⟨(q.save_low (by decide) (by decide)).trans input.init.rank,
     (q.save_low (by decide) (by decide)).trans input.init.height,
     (q.save_low (by decide) (by decide)).trans input.init.base⟩
  refine ⟨a,q,q.next,⟨⟨by omega,high,?_,?_,?_⟩,entry,head,
    FlagBank.table input.table (by omega) upper old,?_⟩,
    (q.save_low (by decide) (by decide)).trans input.count⟩
  · unfold next record; omega
  · have count : 0 < k := input.positive
    have := Nat.le_mul_of_pos_left n count
    unfold next record; omega
  · apply Finset.disjoint_left.mpr
    intro i h₁ h₂; rw [mem_rg] at h₁ h₂;omega
  · intro j hj
    have hi : o ≤ j := (Nat.le_add_right o (k*n)).trans ((Nat.le_add_right _ slots).trans hj)
    exact (q.outside (high.trans hi) (.inr hj)).trans (input.clean j hi)

#print axioms program
#print axioms length
#print axioms store
end CVPRelease.MoveBank
