import ExactCVP.ReleaseRootPassTrace

/-! Project the clock trace to the destination and ID store regions. -/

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

open Middle (inRegion region_append region_other)

theorem round_regions (sp : Space w p u B) (r : Ranks a f) (bal : n+b = B)
    (side : Fin u → Bool) (i : Fin u) :
    let xs := roundAccess p a side i b n
    inRegion (p.tmp+2*u) (2*u) xs = [dest p a side i] ∧
    inRegion p.out (3*B) xs = List.range' (p.out+3*n) (3*(hit a side i b).reads) := by
  obtain ⟨lo,hi⟩ := own_bounds p a side i
  obtain ⟨lo',hi'⟩ := dest_bounds r p side i
  have sep := sp.regions
  unfold apart at sep
  have usedLe := (hit_spec a side i b).2
  have inOut (q : ℕ) (hq : q ∈ List.range' (p.out+3*n) (3*(hit a side i b).reads)) :
      p.out ≤ q ∧ q < p.out+3*B := by
    obtain ⟨l,hl,eq⟩ := List.mem_range'.mp hq
    omega
  dsimp only [inRegion]
  rw [round_stores, List.filter_append, List.filter_append]
  constructor
  · rw [List.filter_eq_nil_iff.mpr (fun q hq => by
        have := inOut q hq
        simp only [decide_eq_true_eq]
        omega), List.nil_append]
    have pos : p.tmp+2*u ≤ dest p a side i ∧ dest p a side i < p.tmp+2*u+2*u := by omega
    have neg : ¬p.tmp+2*u ≤ own p a side i := by omega
    simp [pos.1,pos.2,neg]
  · rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (inOut q hq)),
      List.filter_eq_nil_iff.mpr (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        simp only [decide_eq_true_eq]
        omega), List.append_nil]

theorem remaining_regions (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool)
    (balance : k+j = u) (bal : n+b = B) :
    let is := (List.finRange u).drop k
    let xs := remaining p a side b n is
    let res := tail a side k b
    inRegion (p.tmp+2*u) (2*u) xs = (is.take res.events).map (dest p a side) ∧
    inRegion p.out (3*B) xs = List.range' (p.out+3*n) (3*res.partners) := by
  dsimp only
  induction j generalizing k b n with
  | zero =>
    have eq : k = u := by omega
    subst k
    rw [tail_end, List.drop_eq_nil_of_le List.length_finRange.le]
    cases b <;> exact ⟨rfl,rfl⟩
  | succ j ih =>
    cases b with
    | zero => rw [tail_zero, remaining]; exact ⟨by simp [Report.zero]; rfl,rfl⟩
    | succ b =>
      have hk : k < u := by omega
      let i : Fin u := ⟨k,hk⟩
      let h := hit a side i (b+1)
      have le : h.reads ≤ b+1 := (hit_spec a side i (b+1)).2
      obtain ⟨tmp,out⟩ := round_regions sp r bal side i
      obtain ⟨rt,ro⟩ := ih (by omega : k+1+j = u)
        (by omega : n+h.reads+(b+1-h.reads) = B)
      have step := tail_step a side i b
      change tail a side k (b+1) = _ at step
      rw [Middle.suffix_cons hk, remaining, step]
      simp only [region_other, region_append, i, h, tmp, out,
        List.nil_append, rt, ro, Report.step, Nat.one_add, List.take_succ_cons,
        List.map_cons, List.cons_append]
      refine ⟨trivial,?_⟩
      rw [Nat.mul_add 3 h.reads,
          show p.out+3*(n+h.reads) = p.out+3*n+1*(3*h.reads) by omega, List.range'_append]

/-- No zero-fill of ID lanes. Exactly one ID store per consumed trigger
and three consecutive output stores per retained occurrence. -/
theorem schedule_stores (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool) :
    let xs := schedule p a side B
    let res := rootPass a side B
    inRegion (p.tmp+2*u) (2*u) xs = ((List.finRange u).take res.events).map (dest p a side) ∧
    inRegion p.out (3*B) xs = List.range' p.out (3*res.partners) := by
  have sep := sp.regions
  unfold apart at sep
  have init (q len : ℕ) (disj : apart p.tmp (2*u) q len) :
      inRegion q len (Middle.clearAccess p u) = [] := by
    rw [inRegion, Middle.clear_stores]
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    obtain ⟨t,ht,eq⟩ := List.mem_range'.mp (List.mem_reverse.mp hl)
    unfold apart at disj
    simp only [decide_eq_true_eq]
    omega
  have rest := remaining_regions sp r side (Nat.zero_add u) (Nat.zero_add B)
  rw [List.drop_zero,tail_start,Nat.mul_zero,Nat.add_zero] at rest
  dsimp only [schedule]
  rw [region_append, region_append p.out, init _ _ (Or.inl le_rfl),
    init _ _ (by unfold apart; omega), List.nil_append, List.nil_append]
  exact rest

end CVPRelease.RootPass
