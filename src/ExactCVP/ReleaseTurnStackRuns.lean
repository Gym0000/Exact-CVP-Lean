import ExactCVP.ReleaseTurnStackFrame

/-! # The two fixed texts in caller windows and at arbitrary live sites -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open Spec (Coeff)
open OrientFork (Resident)

variable {rs : List Reg} {F n w : ℕ} {W : Window} {m a b : Memory}
    {P : Program} {s t z : State} {x : Coeff n}

theorem scratch : (Spill.scratch ptr).val = 20 := rfl

theorem push_checked (ok : Valid rs) (high : 265 ≤ F) (base : m 212 = (F : ℤ))
    (room : top F rs ≤ W.hi) (fit : width rs m ≤ W.width) :
    ∃ a, Checked W (pushOps rs) m a (pushWrites F rs) ∧ Pushed F rs m a := by
  unfold top at room
  obtain ⟨u, head, parent, anchor, cursor⟩ :=
    link_checked (W := W) high (by omega) base ((le_max_left ..).trans fit)
  have bank (i : ℕ) (hi : i < rs.length) : u rs[i].val = m rs[i].val := by
    apply head.frame
    rw [Finset.mem_insert, not_or]
    exact ⟨by omega, ok.away (List.getElem_mem hi)⟩
  have data : Spill.Fits .save (F+1) rs u W.width := by
    intro i hi
    rw [Spill.src, bank i hi]
    exact width_fit fit hi
  obtain ⟨v, body, saved⟩ := Spill.checked (W := W) ok.1 (by omega : 258 ≤ F+1)
    cursor room data
  have mid : v 212 = ((F+1 : ℕ) : ℤ) :=
    (body.frame _ (ok.1.pointer (by omega))).trans cursor
  obtain ⟨y, tail, finish⟩ := advance_checked high room mid
  have sub₁ : insert F control ⊆ pushWrites F rs := by
    intro j hj
    rw [mem_push, top]
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | h
    · exact .inr (by omega)
    · exact .inl h
  have sub₂ : Spill.writes .save ptr (F+1) rs ⊆ pushWrites F rs := by
    intro j hj
    rw [Spill.mem_save, scratch] at hj
    rw [mem_push, mem_control, top]
    omega
  have sub₃ : ({20, 212} : Finset ℕ) ⊆ pushWrites F rs := by
    intro j hj
    exact sub₁ (Finset.mem_insert_of_mem ((by decide : ({20, 212} : Finset ℕ) ⊆ control) hj))
  have c := ((head.enlarge sub₁).append (body.enlarge sub₂)).append (tail.enlarge sub₃)
  refine ⟨y, c, ⟨⟨high, ?_, ?_, ?_, ?_⟩, finish, c.frame⟩⟩
  · exact (tail.frame _ (by decide)).trans
      ((body.frame _ (by rw [Spill.mem_save, scratch]; omega)).trans anchor)
  · exact (tail.frame _ (by simp; omega)).trans
      ((body.frame _ (by rw [Spill.mem_save, scratch]; omega)).trans parent)
  · intro i hi
    exact (tail.frame _ (by simp; omega)).trans ((saved i hi).trans (bank i hi))
  · intro j lo lt
    exact c.frame _ (by rw [mem_push, mem_control]; omega)

theorem pop_checked (ok : Valid rs) (saved : Saved F rs m b)
    (room : top F rs ≤ W.hi) (fit : width rs m ≤ W.width) (front : bits (b 225) ≤ W.width) :
    ∃ v, Checked W (popOps rs) b v (popWrites rs) ∧ Popped rs m b v := by
  have high := saved.high
  unfold top at room
  have old : bits (b F) ≤ W.width := by
    rw [saved.parent]
    exact (le_max_left ..).trans fit
  obtain ⟨u, head, parent, cursor⟩ :=
    unlink_checked (W := W) high (by omega) saved.anchor old
  have cells (i : ℕ) (hi : i < rs.length) : u (F+1+i) = m rs[i].val :=
    (head.frame _ (by rw [mem_control]; omega)).trans (saved.words i hi)
  have data : Spill.Fits .restore (F+1) rs u W.width := by
    intro i hi
    rw [Spill.src, cells i hi]
    exact width_fit fit hi
  obtain ⟨v, body, restored⟩ := Spill.checked (W := W) ok.1 (by omega : 258 ≤ F+1)
    cursor room data
  have sub₁ : control ⊆ popWrites rs := Finset.subset_union_left
  have sub₂ : Spill.writes .restore ptr (F+1) rs ⊆ popWrites rs := by
    intro j hj
    rw [Spill.mem_restore, scratch] at hj
    rw [mem_pop, mem_control]
    exact hj.imp_left Or.inl
  have sub₃ : ({20, 212} : Finset ℕ) ⊆ popWrites rs :=
    Finset.Subset.trans (by decide : ({20, 212} : Finset ℕ) ⊆ control) sub₁
  have start := (head.enlarge sub₁).append (body.enlarge sub₂)
  have same : v 225 = b 225 := start.frame _ (ok.ports (.inr rfl))
  obtain ⟨y, tail, finish⟩ := publish_checked (W := W) (m := v) (by omega) (by rw [same]; exact front)
  have c := start.append (tail.enlarge sub₃)
  refine ⟨y, c, c.frame, ?_, ?_, finish.trans same⟩
  · have avoid : 257 ∉ Spill.writes .restore ptr (F+1) rs := by
      rw [Spill.mem_restore, scratch]
      rintro (e | ⟨r, _, e⟩) <;> omega
    exact (tail.frame _ (by decide)).trans ((body.frame _ avoid).trans (parent.trans saved.parent))
  · intro r hr
    have avoid : r.val ∉ ({20, 212} : Finset ℕ) :=
      fun h => ok.away hr ((by decide : ({20, 212} : Finset ℕ) ⊆ control) h)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact (tail.frame _ avoid).trans ((restored i hi).trans (cells i hi))

theorem push_runs (ok : Valid rs) (h : Entry F m) (room : top F rs ≤ W.hi)
    (fit : width rs m ≤ W.width) :
    Runs W (push rs) m (ticks rs) (pushWrites F rs)
      (fun a => Pushed F rs m a ∧ Entry (top F rs) a) ∧
    PrefixIn (push rs) m (ticks rs) (pushWrites F rs) := by
  obtain ⟨_, c, out⟩ := push_checked ok h.high h.cursor room fit
  rw [← push_length]
  exact ⟨c.exactRun.runs ⟨out, out.entry h.clean⟩, c.exactRun.writes⟩

theorem pop_runs (ok : Valid rs) (h : Pushed F rs m a) (g : Returned (top F rs) a x b)
    (room : top F rs ≤ W.hi) (fit : width rs m ≤ W.width) (front : bits (b 225) ≤ W.width) :
    Runs W (pop rs) b (ticks rs) (popWrites rs)
      (fun v => Popped rs m b v ∧ Resumed F rs m x v) ∧
    PrefixIn (pop rs) b (ticks rs) (popWrites rs) := by
  have saved := h.keep g.toProtected
  obtain ⟨_, c, out⟩ := pop_checked ok saved room fit front
  rw [← pop_length]
  exact ⟨c.exactRun.runs ⟨out, out.result ok saved g.row⟩, c.exactRun.writes⟩

/-- The physical push also works on dirty space. Cleanliness is used only to pass a clean suffix. -/
theorem push_placed (ok : Valid rs) (high : 265 ≤ F) (base : s.mem 212 = (F : ℤ))
    (live : s.halted = false) (here : Guest.Placed P s.pc (image (pushOps rs))) :
    ∃ t, Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s t ∧
      Pushed F rs s.mem t.mem := by
  obtain ⟨_, c, out⟩ := push_checked (W := win (top F rs) (width rs s.mem))
    ok high base le_rfl le_rfl
  obtain ⟨t, paid, eq⟩ := placed c live here
  exact ⟨t, paid, eq.symm ▸ out⟩

theorem pop_placed_bound (ok : Valid rs) (saved : Saved F rs m z.mem)
    (fit : width rs m ≤ w) (front : bits (z.mem 225) ≤ w)
    (live : z.halted = false) (here : Guest.Placed P z.pc (image (popOps rs))) :
    ∃ t, Paid P (popOps rs) (top F rs) w (popWrites rs) z t ∧ Popped rs m z.mem t.mem := by
  obtain ⟨_, c, out⟩ := pop_checked (W := win (top F rs) w) ok saved le_rfl fit front
  obtain ⟨t, paid, eq⟩ := placed c live here
  exact ⟨t, paid, eq.symm ▸ out⟩

/-- No width hypothesis, no frame on the low bank, and no assumption about intermediate writes. -/
theorem pop_placed (ok : Valid rs) (h : Pushed F rs m a)
    (g : Returned (top F rs) a x z.mem) (live : z.halted = false)
    (here : Guest.Placed P z.pc (image (popOps rs))) :
    ∃ t, Paid P (popOps rs) (top F rs) (max (width rs m) (bits (z.mem 225))) (popWrites rs) z t ∧
      Popped rs m z.mem t.mem ∧ Resumed F rs m x t.mem := by
  have saved := h.keep g.toProtected
  obtain ⟨t, paid, out⟩ := pop_placed_bound ok saved (le_max_left ..) (le_max_right ..) live here
  exact ⟨t, paid, out, out.result ok saved g.row⟩

#print axioms push_runs
#print axioms pop_runs
#print axioms push_placed
#print axioms pop_placed

end CVPRelease.TurnStack
