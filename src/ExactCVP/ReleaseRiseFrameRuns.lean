import ExactCVP.ReleaseRiseFrameMemory

/-! # Library composition for both fixed fragments and an arbitrary text -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

theorem entry_path (h : Input F m)
    (save : Spill.Checked W (Spill.ops .save free 0 fields) m u (Spill.writes .save free F fields))
    (order : Spill.Ordered .save F fields m u)
    (move : Spill.Checked W publish u a publishWrites) :
    Edge.ExactRun W enter m a 31 (entryWrites F) ∧ Call F m a := by
  have ptr : u 164 = (F : ℤ) := (save.frame _ (save_valid.pointer (by
    have := h.high
    omega : 258 ≤ F))).trans h.free
  have first := save.exactRun
  rw [Spill.ops_length,fields_length] at first
  have path : Edge.ExactRun W enter m a 31 (entryWrites F) :=
    (first.enlarge Finset.subset_union_left).seq (move.exactRun.enlarge Finset.subset_union_right)
  exact ⟨path,make_call h order move ptr path.frame⟩

theorem exit_path (h : Saved F m b)
    (move : Spill.Checked W capture b u captureWrites)
    (load : Spill.Checked W (Spill.ops .restore link 0 fields) u v
      (Spill.writes .restore link F fields))
    (order : Spill.Ordered .restore F fields u v) :
    Edge.ExactRun W leave b v 31 exitWrites ∧ Return F m b v := by
  have last := load.exactRun
  rw [Spill.ops_length,fields_length] at last
  have path : Edge.ExactRun W leave b v 31 exitWrites :=
    (move.exactRun.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right)
  exact ⟨path,make_return h (capture_result move) order load.frame path.frame⟩

theorem entry_exact (h : Input F m) (room : F+9 ≤ W.hi) (wide : savedWidth m ≤ W.width) :
    ∃ a, Edge.ExactRun W enter m a 31 (entryWrites F) ∧ Call F m a := by
  have hi := h.high
  have addr : m free.val = (F : ℤ) := h.free
  obtain ⟨u,save,order⟩ := Spill.checked (W := W) save_valid (by omega) addr room (save_fits wide)
  have ptr : u 164 = (F : ℤ) := (save.frame _ (save_valid.pointer (by omega : 258 ≤ F))).trans h.free
  have fit : bits (u 164) ≤ (W.env 0).width := by
    rw [ptr]
    exact address_word (by omega)
  exact ⟨_,entry_path h save order (publish_checked (by omega) fit)⟩

theorem exit_exact (h : Saved F m b) (room : F+9 ≤ W.hi)
    (wide : savedWidth m ≤ W.width) (out : outputWidth b ≤ W.width) :
    ∃ v, Edge.ExactRun W leave b v 31 exitWrites ∧ Return F m b v := by
  have hi := h.high
  have move := capture_checked (by omega : 258 ≤ W.hi) out
  have issue := h.copy (capture_result move)
  have anchor : evalBlock capture b link.val = (F : ℤ) := issue.anchor
  obtain ⟨v,load,order⟩ := Spill.checked (W := W) restore_valid (by omega) anchor room
    (issue.fits wide)
  exact ⟨v,exit_path h move load order⟩

theorem enter_runs (h : Input F m) (room : F+9 ≤ W.hi) (wide : savedWidth m ≤ W.width) :
    Runs W enter m 31 (entryWrites F) (Call F m) ∧ PrefixIn enter m 31 (entryWrites F) := by
  obtain ⟨_,path,post⟩ := entry_exact h room wide
  exact ⟨path.runs post,path.writes⟩

theorem leave_runs (h : Saved F m b) (room : F+9 ≤ W.hi)
    (wide : savedWidth m ≤ W.width) (out : outputWidth b ≤ W.width) :
    Runs W leave b 31 exitWrites (Return F m b) ∧ PrefixIn leave b 31 exitWrites := by
  obtain ⟨_,path,post⟩ := exit_exact h room wide out
  exact ⟨path.runs post,path.writes⟩

def footprint (F : ℕ) (E : Finset ℕ) := entryWrites F ∪ (E ∪ exitWrites)

/-- E may include the whole spill and the link. Even a worker touching
both is admissible if it repairs them before returning. -/
theorem wrap_runs {worker : Text} {E : Finset ℕ} {n : ℕ} {post : Memory → Memory → Prop}
    (h : Input F m) (room : F+9 ≤ W.hi) (wide : savedWidth m ≤ W.width)
    (body : ∀ a, Call F m a → Runs W worker a n E
      (fun b => Kept F a b ∧ outputWidth b ≤ W.width ∧ post a b)) :
    Runs W (wrap worker) m (31+(n+31)) (footprint F E)
      (fun v => ∃ a b, Call F m a ∧ Kept F a b ∧ post a b ∧ Return F m b v) := by
  apply (enter_runs h room wide).1.seq
  intro a _ call
  apply (body a call).seq
  rintro b _ ⟨kept,fit,result⟩
  apply (leave_runs (call.toSaved.keep kept) room wide fit).1.result
  exact fun _ _ back => ⟨a,b,call,kept,result,back⟩

/-- With exact worker fuel the prefix theorem covers the entire image. -/
theorem wrap_exact {worker : Text} {E : Finset ℕ} {n : ℕ}
    (room : F+9 ≤ W.hi) (wide : savedWidth m ≤ W.width)
    (first : Edge.ExactRun W enter m a 31 (entryWrites F)) (call : Call F m a)
    (body : Edge.ExactRun W worker a b n E) (kept : Kept F a b)
    (out : outputWidth b ≤ W.width) :
    ∃ v, Edge.ExactRun W (wrap worker) m v (31+(n+31)) (footprint F E) ∧
      PrefixIn (wrap worker) m (31+(n+31)) (footprint F E) ∧
      SameOutside (footprint F E) m v ∧ Return F m b v := by
  obtain ⟨v,last,result⟩ := exit_exact (call.toSaved.keep kept) room wide out
  have path : Edge.ExactRun W (wrap worker) m v (31+(n+31)) (footprint F E) :=
    (first.enlarge Finset.subset_union_left).seq
      (((body.enlarge Finset.subset_union_left).seq
        (last.enlarge Finset.subset_union_right)).enlarge Finset.subset_union_right)
  exact ⟨v,path,path.writes,path.frame,result⟩

#print axioms entry_exact
#print axioms exit_exact
#print axioms enter_runs
#print axioms leave_runs
#print axioms wrap_runs
#print axioms wrap_exact

end CVPRelease.RiseFrame
