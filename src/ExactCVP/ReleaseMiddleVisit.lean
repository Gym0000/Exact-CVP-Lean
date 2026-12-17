import ExactCVP.ReleaseMiddleEmit

/-!
# One physical arrival

The first branch is entered precisely on a missing lane. The partner
branch is nested inside it, so even a completed home cannot emit again.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem first_exact (sp : Space w p u) (hn : hs.length < u) (old : Stored p s hs m)
    (ptr : m 209 = (p.out : ℤ)) (pos : Groups.Position i.val j m)
    (h : Probed p x b (s x) m) :
    let ps := burst b i (lane (s x) (!b))
    Exact w first m (4+(3+21*ps.length)) (touch p u (hs ++ ps).length)
      (fun z => z 28 = 0 ∧ Stored p (Function.update s x (fill (s x) b i)) (hs ++ ps) z) := by
  intro ps
  have top := sp.tmpHigh
  have low := sp.outHigh
  have addr := mem_rg.mp (slot_mem p x b)
  have sep := sp.regions
  unfold apart at sep
  have sub : ({24,28,29} : Finset ℕ) ⊆ work := by
    simp [Finset.insert_subset_iff, mem_work]
  have start := claim_exact sp old.cells pos.unit pos.idx h.own h.other
  refine start.seq (Finset.insert_subset_iff.mpr ⟨slot_touch p x b,sub.trans work_touch⟩) ?_
  rintro v fv ⟨off,here,partner⟩
  have reg (q : ℕ) (hi : q ≤ 256) (h₁ : q ≠ 24) (h₂ : q ≠ 28) (h₃ : q ≠ 29) : v q = m q :=
    fv _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have f := fv.mono (Finset.insert_subset_insert _ (sub.trans work_sub))
  have cells := old.cells.write sp.tmpHigh f here
  have table : Hits p hs v := by
    apply old.hits.frame
    intro q lo hi
    exact f _ (by simp only [Finset.mem_insert, mem_regs]; omega)
  have saved : Stored p (Function.update s x (fill (s x) b i)) hs v :=
    ⟨cells, (reg _ (by decide) (by decide) (by decide) (by decide)).trans old.count, table⟩
  exact partner_exact sp hn saved
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans ptr)
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans pos.unit)
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans pos.idx)
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans h.flag) partner off

/-- Seen sides take only the exit transfer and leave the entire data state intact. -/
theorem seen_exact (sp : Space w p u) (old : Stored p s hs m)
    (h : Probed p x b (s x) m) (seen : lane (s x) b = some y) :
    Exact w (.whilePos r[28] first) m 3 {ctl} (Stored p s hs) := by
  have zero : m 28 = 0 := by rw [h.test, fresh, seen]; rfl
  exact stop_exact sp.room (by simp) zero (old.ctrl sp)

theorem arrive_exact (sp : Space w p u) (hn : hs.length < u) (old : Stored p s hs m)
    (ptr : m 209 = (p.out : ℤ)) (pos : Groups.Position i.val j m)
    (h : Probed p x b (s x) m) :
    let t := (s x).arrive b i
    Exact w (.whilePos r[28] first) m (3+10*fresh (lane (s x) b)+21*t.2.length)
      (touch p u (hs ++ t.2).length) (Stored p (Function.update s x t.1) (hs ++ t.2)) := by
  dsimp only
  cases e : lane (s x) b with
  | some y =>
    rw [arrive_seen e i]
    simp only [Function.update_eq_self, List.append_nil]
    exact (seen_exact sp old h e).mono (Finset.singleton_subset_iff.mpr ctrl_touch)
      (fun _ _ stored => stored)
  | none =>
    rw [arrive_fresh e i]
    have one : m 28 = 1 := by rw [h.test, e]; rfl
    have on : 0 < m (r[28] : Fin 256).val := by change 0 < m 28; omega
    have wide : bits (m (r[28] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 28) ≤ _
      rw [one]
      exact address_word (i := 1) (by have := sp.room; omega)
    have path := first_exact sp hn old ptr pos h
    have cost (l : ℕ) : 3+10*fresh (u := u) none+21*l = 1+(4+(3+21*l))+2+3 := by
      simp only [fresh, ite_true]
      omega
    rw [cost]
    exact once_exact sp.room ctrl_touch on wide path (fun _ q => q.1) (fun _ q => q.2.ctrl sp)

def visitCost (a : Layout u) (side : Fin u → Bool) (s : Bank u) (i : Fin u) : ℕ :=
  12 + (3 + 10*fresh (lane (s (a.addr i)) (side i)) + 21*(midStep a side s i).2.length)

/-- A complete visit refines precisely one supplied chronological step. -/
theorem visit_exact (sp : Space w p u) (st : StateAt p a side i.val j s hs m) :
    let t := midStep a side s i
    Exact w visit m (visitCost a side s i) (touch p u (hs ++ t.2).length)
      (Stored p t.1 (hs ++ t.2)) := by
  intro t
  have sub : rg 24 5 ⊆ work := by
    intro q hq
    have := mem_rg.mp hq
    rw [mem_work]
    omega
  have read := inspect_exact sp st.data st.pos st.stored.cells
  refine read.seq (j := 3+10*fresh (lane (s (a.addr i)) (side i))+21*t.2.length)
    (sub.trans work_touch) ?_
  intro v fr h
  have stored := st.stored.keep sp (fr.mono (sub.trans work_sub)) (fr _ (by simp))
  have pos := st.pos.keep fr (by intro q hq; rw [mem_rg]; omega)
  exact arrive_exact sp (st.bound.trans_lt i.isLt) stored ((fr _ (by simp)).trans st.data.out)
    pos h

theorem visit_run (sp : Space w p u) (st : StateAt p a side i.val j s hs m) :
    let t := midStep a side s i
    Runs w visit m 46 (touch p u (hs ++ t.2).length) (Stored p t.1 (hs ++ t.2)) := by
  have small : (midStep a side s i).2.length ≤ 1 := (First.burst _ _ _).1
  exact (visit_exact sp st).runs.mono (Finset.Subset.refl _) (by
    unfold visitCost fresh
    split <;> omega) (fun _ _ h => h)

end CVPRelease.Middle
