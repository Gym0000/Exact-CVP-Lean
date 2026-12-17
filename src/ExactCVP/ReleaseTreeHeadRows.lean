import ExactCVP.ReleaseTreeHeadCost
import ExactCVP.ReleaseShearRAM

/-! # When can the same physical reverse rows serve every key? -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LevelReuse

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

def zeroMap (d r : ℕ) : Maps (15*d) r := fun _ _ => ⟨0, by decide⟩
def oneRow (i : Fin (15*d)) (r : ℕ) : Maps (15*d) r :=
  fun l _ => if l = i then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Changing a single cross-block bit adds the positive pivot to the
unreduced numerator of the corresponding off-diagonal field. -/
theorem pivot_change (C : Cache (15*d+r)) (i : Fin (15*d)) (j : Fin r) (J : ℕ) :
    let x := i.castAdd r
    let y := j.natAdd (15*d)
    GramCore.dot (C.entries x) (fun k => Shear.T (oneRow i r) J k y) =
    C.entries x x + GramCore.dot (C.entries x) (fun k => Shear.T (zeroMap d r) J k y) := by
  intro x y
  rw [GramCore.dot_eq,GramCore.dot_eq,Fin.sum_univ_add,Fin.sum_univ_add]
  have bit (k : Fin (15*d)) : ((oneRow i r k j).val : ℤ) = if k = i then 1 else 0 := by
    by_cases e : k = i <;> simp only [oneRow,e,ite_true,ite_false] <;> rfl
  have z (k : Fin (15*d)) : ((zeroMap d r k j).val : ℤ) = 0 := rfl
  simp only [y,Shear.T_left_right,Shear.T_right_right,bit,z,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,zero_add,x]


theorem field_changes (C : Cache (15*d+r)) (i : Fin (15*d)) (j : Fin r) (J : ℕ)
    (pos : 0 < C.entries (i.castAdd r) (i.castAdd r)) :
    row C (oneRow i r) J (i.castAdd r) (j.natAdd (15*d)) ≠
      row C (zeroMap d r) J (i.castAdd r) (j.natAdd (15*d)) := by
  have lt : (i.castAdd r).val < (j.natAdd (15*d)).val :=
    i.isLt.trans_le (Nat.le_add_right ..)
  have nz : (C.entries (i.castAdd r) (i.castAdd r) : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have den : (divisor C (oneRow i r) J (i.castAdd r) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero pos.ne' (Shear.T_diag_ne_zero (oneRow i r) J (i.castAdd r)))
  have eq : divisor C (zeroMap d r) J (i.castAdd r) =
      divisor C (oneRow i r) J (i.castAdd r) := by simp only [divisor,Shear.T_diag]
  rw [row,row,ite_eq_left lt,ite_eq_left lt,entry,entry,LevelReuse.div_eq,LevelReuse.div_eq,eq,
    pivot_change C i j J,Int.cast_add]
  intro h
  exact nz (add_right_cancel (((div_left_inj₀ den).mp h).trans (zero_add _).symm))

theorem ReadyRows.no_mix (h : ReadyRows a q m) (full : LinearIndependent ℚ q.A.col)
    (hd : 0 < d) (hr : 0 < r) (hc : 0 < c) : False := by
  let p : ShearRAM.Pointers := ⟨0,0,0,a.rows⟩
  let C := prepare q.A q.t
  let i : Fin (15*d) := ⟨0,by omega⟩
  let j : Fin r := ⟨0,hr⟩
  let l : Fin c := ⟨0,hc⟩
  let dst := (ShearRAM.loc p (15*d+r) l).dst
  have atRow (M : Maps (15*d) r) :
      WordsAt m dst (words C M q.J (i.castAdd r)) := by
    have data := h.data M
    rw [← VarianceRAM.Waiting.rows_eq (keyed q M).base.leaf.problem full] at data
    exact (ShearRAM.rows_iff (p := p) (F := C) (cut := q.hk) (M := M)
      (J := q.J) (m := m)).mp data l
  have cell (M : Maps (15*d) r) := (CenterRAM.row_fields.mp (atRow M)).2.2 (j.natAdd (15*d))
  have one := cell (oneRow i r)
  have zero := cell (zeroMap d r)
  apply field_changes C i j q.J (LevelReuse.raw q.t full (i.castAdd r)).2.2.1
  exact Rat.ext (one.1.symm.trans zero.1) (Int.ofNat_inj.mp (one.2.symm.trans zero.2))

/-- The arrays at 155 are already usable for every outcome precisely in
these boundary cases. The pair array does not have this restriction. -/
theorem readyRows_iff (room : a.rows + c * (2+2*(15*d+r)) ≤ a.p) (full : LinearIndependent ℚ q.A.col) :
    ReadyRows a q m ↔ WordsAt m a.rows q.base.leaf.problem.rows ∧
      (c = 0 ∨ d = 0 ∨ r = 0) := by
  constructor
  · intro h
    refine ⟨h.data q.M,?_⟩
    by_contra! ne
    exact h.no_mix full (by omega) (by omega) (by omega)
  · rintro ⟨words,zero⟩
    refine ⟨room,fun M => ?_⟩
    rcases zero with rfl | empty
    · simp [ReverseRAM.Problem.rows,wordsAt_nil]
    · have e : M = q.M := by
        funext i j
        have := i.isLt
        have := j.isLt
        omega
      rw [e]
      exact words

/-- Necessity uses only the producer handoff and preservation of the
old heap. Any implementation with that same row pointer must obey it. -/
theorem fixed_rows_necessary (h : Entry a q m) (room : a.rows + c * (2+2*(15*d+r)) ≤ a.p)
    (ret : Maps (15*d) r → Memory)
    (fr : ∀ M, Earlier a m (ret M))
    (ports : ∀ M, LeafPorts.Input (keyed q M) (a.bases d r) a.k (ret M)) :
    c = 0 ∨ d = 0 ∨ r = 0 := by
  apply ((readyRows_iff room h.valid.full (m := m) (a := a)).mp ?_).2
  refine ⟨room,fun M => ?_⟩
  have back : Earlier a (ret M) m := fun i l u => (fr M i l u).symm
  exact back.words h.fit.rowsHigh room (keyed q M).base.leaf.problem.rows_length
    (ports M).arrays.rows

#print axioms field_changes
#print axioms readyRows_iff
#print axioms fixed_rows_necessary
end CVPRelease.TreeHead
