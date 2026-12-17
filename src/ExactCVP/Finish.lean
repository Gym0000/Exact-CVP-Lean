import ExactCVP.Request
import LinftySVP.Algorithm.SpaceFromTime
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

noncomputable section

def image (t : Text) : Program := compileWith ctl (lowered t)

theorem on_image (t : Text) : At (image t) 0 (fragment ctl (lowered t) 0) := by
  unfold image
  rw [compileWith_eq_fragment]
  exact (At.self _).left

-- Adapted to the original namespace from CVPBase/RAM/InputSpace.lean, CVPBase contributors (2026).
theorem input_space (x : List Bool) :
    space (loadBits x) ≤ (x.length + 1) * (x.length.size + 3) := by
  classical
  have cell (a : ℕ) (ha : a ∈ Finset.range (x.length + 1)) :
      addressBits a + bits (loadBits x a) + 1 ≤ x.length.size + 3 := by
    obtain _ | i := a
    · rw [loadBits_header]
      change 0 + x.length.size + 1 ≤ _
      omega
    · have hi : i + 1 ≤ x.length := by simpa using Finset.mem_range.mp ha
      have ha' : addressBits (i + 1) ≤ x.length.size := Nat.size_le_size hi
      have h := loadBits_bit x ⟨i, hi⟩
      rw [show 1 + (⟨i, hi⟩ : Fin x.length).val = i + 1 by simp [Nat.add_comm]] at h
      have hw : bits (loadBits x (i + 1)) ≤ 2 := by rw [h]; split <;> decide
      exact (Nat.add_le_add_right (Nat.add_le_add ha' hw) 1)
  change (loadBits x).support.sum (fun a => addressBits a + bits (loadBits x a) + 1) ≤ _
  calc
    _ ≤ ∑ a ∈ Finset.range (x.length + 1),
        (addressBits a + bits (loadBits x a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (loadBits_support_subset x) (by intros; omega)
    _ ≤ ∑ _a ∈ Finset.range (x.length + 1), (x.length.size + 3) := Finset.sum_le_sum cell
    _ = _ := by simp


theorem final_halt {P : Program} {z : State} (live : z.halted = false)
    (halt : P[z.pc]? = some .halt) {l : ℕ} (pos : 1 ≤ l) :
    run P l z = PMF.pure (z.advance 1 z.pc z.mem true) := by
  rw [show l = 1+(l-1) by omega,run_add,run_one,step_halt P z live halt,PMF.pure_bind]
  exact run_halted _ _ _ rfl

/-- Cost and exit of the same ordered execution in an arbitrary caller. -/
theorem placed {w : Window} {body : Text} {s : State} {P : Program} {cap L : ℕ}
    {writes : Finset ℕ} {post : Memory → Prop}
    (h : Runs w body s.mem cap writes post) (live : s.halted = false)
    (hw : WellFormed s) (arr : At P s.pc (fragment ctl (lowered body) s.pc))
    (hl : s.pc + (lowered body).size ≤ L) :
    ∃ (k : ℕ) (z : State), k ≤ cap ∧ run P k s = PMF.pure z ∧
      z.halted = false ∧ z.pc = s.pc + (lowered body).size ∧ post z.mem ∧
      SameOutside writes s.mem z.mem ∧ WritePrefix P s k writes ∧
      PrefixBounds P s k w.hi (w.env L).width ∧
      z.time ≤ s.time + w.unit L * cap ∧ z.peak ≤ s.peak + 2 * (z.time-s.time) := by
  obtain ⟨m,k,path,hk,good,frame,we⟩ := h
  obtain ⟨z,mem,pc,off,span⟩ := path s rfl
  have hZ := span P live arr L hl
  refine ⟨k,z,hk,hZ.run,off live,pc,mem.symm ▸ good,mem.symm ▸ frame,
    we P s rfl live arr,hZ.prefix,hZ.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _),?_⟩
  exact peak_le_initial_plus_twice_elapsed P k s z hw (by rw [hZ.run]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)

/-- Affine peak accounting from any live return site, including the halt. -/
theorem finish_tail {w : Window} {body : Text} {s : State} {P : Program} {cap L fuel : ℕ}
    {writes : Finset ℕ} {post : Memory → Prop}
    (h : Runs w body s.mem cap writes post) (live : s.halted = false)
    (arr : At P s.pc (fragment ctl (lowered body) s.pc))
    (hl : s.pc + (lowered body).size ≤ L)
    (halt : P[s.pc+(lowered body).size]? = some .halt) (hf : cap+1 ≤ fuel) :
    ∃ z, run P fuel s = PMF.pure z ∧ z.halted = true ∧ post z.mem ∧
      SameOutside writes s.mem z.mem ∧ z.time ≤ s.time + w.unit L * cap + 1 ∧
      PrefixBounds P s fuel w.hi (w.env L).width := by
  obtain ⟨m,k,path,hk,ok,fr,_⟩ := h
  obtain ⟨z,mem,pc,off,span⟩ := path s rfl
  have hZ := span P live arr L hl
  have op : P[z.pc]? = some .halt := by rw [pc]; exact halt
  have law : run P fuel s = PMF.pure (z.advance 1 z.pc z.mem true) := by
    rw [show fuel=k+(fuel-k) by omega,run_add,hZ.run,PMF.pure_bind]
    exact final_halt (off live) op (by omega)
  refine ⟨_,law,rfl,mem.symm ▸ ok,mem.symm ▸ fr,?_,?_⟩
  · exact Nat.add_le_add_right (hZ.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)) _
  · rw [show fuel=k+(fuel-k) by omega]
    refine hZ.prefix.append hZ.run ?_
    intro u hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    intro j _ v hv runv i fetch
    by_cases j0 : j = 0
    · subst j
      have ez : v = u := (PMF.mem_support_pure_iff _ _).mp hv
      subst v
      obtain rfl := Option.some.inj (fetch.symm.trans op)
      trivial
    · rw [final_halt (off live) op (by omega : 1 ≤ j)] at hv
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      contradiction

theorem fromBits {w : Window} {t : Text} {a : List Bool} {cap fuel : ℕ}
    {E : Finset ℕ} {post : Memory → Prop}
    (h : Runs w t (loadBits a) cap E post) (hf : cap+1 ≤ fuel) :
    ∃ z, execute (image t) a fuel = PMF.pure z ∧ z.halted = true ∧ post z.mem ∧
      SameOutside E (loadBits a) z.mem ∧ z.time ≤ w.unit (lowered t).size * cap + 1 ∧
      z.peak ≤ (a.length+1)*(a.length.size+3) + 2*z.time ∧
      PrefixBounds (image t) (init (loadBits a)) fuel w.hi (w.env (lowered t).size).width := by
  have hhalt := compileWith_halt ctl (lowered t)
  obtain ⟨z,law,stop,ok,fr,tm,bounds⟩ := finish_tail (s := init (loadBits a))
    (P := image t) (L := (lowered t).size) h rfl (on_image t)
    (Nat.zero_add _).le (by rw [show (init (loadBits a)).pc = 0 from rfl,Nat.zero_add]; exact hhalt) hf
  have pk := peak_le_input_plus_twice_time (image t) fuel (loadBits a) z
    (by rw [law]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  exact ⟨z,law,stop,ok,fr,by simpa only [init,FasterSVP.RAM.init,Nat.zero_add] using tm,
    pk.trans (Nat.add_le_add_right (input_space a) _),bounds⟩
end
end Pilot.R
