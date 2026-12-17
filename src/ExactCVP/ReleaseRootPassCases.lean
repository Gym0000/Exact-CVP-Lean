import ExactCVP.ReleaseRootPassSort

/-! Empty inputs and one populated key, including repeated payloads. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

/-- Either initial stop condition avoids all ID and output stores, even
transiently. Only count cells and registers appear in this frame. -/
theorem idle_exact (sp : Space w p u B) (data : Input p a side B m) (idle : B = 0 ∨ u = 0) :
    Exact w root m (12*u+18) (regs ∪ rg p.tmp (2*u))
      (fun z => Sources p a side z ∧ z 202 = 0 ∧ z 204 = (B : ℤ) ∧ z 205 = (p.out : ℤ) ∧
        z ctl = 1 ∧ Cells p a side 0 z ∧ WordsAt z p.out (Burst.encode (rootPass a side B).out)) := by
  have nil : rootPass a side B = .zero := by
    rw [← tail_start]
    rcases idle with h | h
    · rw [h,tail_zero]
    · subst u
      exact tail_end a side B
  have sub : Middle.regs ⊆ regs := by decide
  rw [show 12*u+18 = 12*u+6+(6+(3+3)) by omega]
  refine (clear_exact sp data).seq (Finset.union_subset_union sub (Finset.Subset.refl _)) ?_
  rintro v _ ⟨saved,blank⟩
  refine (setup_exact sp saved blank).seq
    ((by decide : rg 30 3 ∪ {202,205} ⊆ regs).trans Finset.subset_union_left) ?_
  intro z _ core
  refine (test_exact sp (Nat.zero_le _) core).seq
    ((by decide : ({33} : Finset ℕ) ⊆ regs).trans Finset.subset_union_left) ?_
  intro t _ ready
  have off : t 33 = 0 := by rw [ready.gate, Burst.gate]; split <;> omega
  have done := ready.ctrl sp
  refine Middle.stop_exact sp.room (Finset.mem_union_left _ ctrl_mem) off
    ⟨done.data,done.idx,done.quota,done.ptr,by simp,done.cells,?_⟩
  rw [nil]
  exact wordsAt_nil _ _

theorem zero_capacity (sp : Space w p u 0) (data : Input p a side 0 m) :
    Runs w root m (12*u+18) (regs ∪ rg p.tmp (2*u))
      (fun z => Sources p a side z ∧ z 202 = 0 ∧ z 204 = 0 ∧ z 205 = (p.out : ℤ) ∧
        ∀ q < 2*u, z (p.tmp+2*u+q) = m (p.tmp+2*u+q)) := by
  have high := sp.tmpHigh
  refine (idle_exact sp data (Or.inl rfl)).runs.result ?_
  rintro v fr ⟨src,idx,quota,ptr,_⟩
  exact ⟨src,idx,quota,ptr,fun _ _ =>
    fr _ (by simp only [Finset.mem_union,mem_regs,mem_rg]; omega)⟩

theorem empty_run {a : Layout 0} {side : Fin 0 → Bool} (sp : Space w p 0 B)
    (data : Input p a side B m) :
    Runs w root m 18 regs (fun z => Sources p a side z ∧ z 202 = 0 ∧ z 204 = (B : ℤ) ∧
      z 205 = (p.out : ℤ) ∧ ∀ q, 256 < q → z q = m q) := by
  have path := (idle_exact sp data (Or.inr rfl)).runs
  rw [Nat.mul_zero,rg_zero,Finset.union_empty] at path
  refine path.result ?_
  rintro v fr ⟨src,idx,quota,ptr,_⟩
  exact ⟨src,idx,quota,ptr,fun _ _ => fr _ (by rw [mem_regs]; omega)⟩

theorem no_pairs (a : Layout u) (same : ∀ i, side i = d) (B : ℕ) :
    (rootPass a side B).out = [] := by
  have eq : a.Exact a.home := fun _ _ => Iff.rfl
  have valid := rootPass_trace eq side B
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have legal := (valid.valid t ht).2
  have left := legal.left_side
  have right := legal.right_side
  rw [same] at left right
  exact Bool.false_ne_true (left.symm.trans right)

theorem one_side_run (sp : Space w p u B) (data : Input p (byHome f) side B m)
    (same : ∀ i, side i = d) :
    Runs w root m (44*u+18) (scratch p u)
      (fun z => Result p (byHome f) side B z ∧ z 204 = (B : ℤ) ∧
        ∀ q < 3*B, z (p.out+q) = m (p.out+q)) := by
  have nil := no_pairs (byHome f) same B
  have ⟨ev,len,_⟩ := rootPass_visits (byHome f) side B
  rw [nil,List.length_nil] at len
  refine (root_exact sp (canonical f) data).runs.mono ?_ ?_ ?_
  · simp [footprint,writes,nil]
  · unfold ticks
    omega
  · intro z fr res
    exact ⟨res,by rw [res.quota,len,Nat.sub_zero],fun q hq => unused sp fr q (by simp [nil]) hq⟩

def oneRow (side : Fin u → Bool) (k : ℕ) (d : Bool) :=
  ((List.finRange u).take k).filter fun i => decide (side i = d)

theorem one_bucket_run (sp : Space w p u B) (data : Input p (byHome f) side B m)
    (same : ∀ i, f i = n) :
    let res := rootPass (byHome f) side B
    Runs w root m (budget u B) (footprint p (byHome f) side B)
      (fun z => Result p (byHome f) side B z ∧ Slots.multiplicity f n = u ∧
        ∀ i d, z (slot p ((byHome f).addr i) d) = ((oneRow side res.events d).length : ℤ) ∧
          WordsAt z (base p ((byHome f).addr i) d) (Radix.encode (oneRow side res.events d))) := by
  intro res
  refine (root_run sp data).result ?_
  intro z _ h
  refine ⟨h,Slots.constant_multiplicity same,?_⟩
  intro i d
  have eq (l : Fin u) : (byHome f).addr l = (byHome f).addr i :=
    ((Middle.byHome_exact f).addr_eq _ _).mpr ((same l).trans (same i).symm)
  have rowEq : earlier (byHome f) side res.events ((byHome f).addr i) d = oneRow side res.events d := by
    simp [earlier,oneRow,eq]
  rw [← rowEq]
  exact ⟨h.cells.counts i d,h.cells.ids i d⟩

end CVPRelease.RootPass
