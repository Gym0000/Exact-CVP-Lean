import ExactCVP.ReleaseRootPassDest

/-! The complete ordered projection to ID loads, including the clipped last row. -/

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

open Slots (Access)

def idLoads (p : Bases) (u : ℕ) (xs : List Access) :=
  (xs.filterMap Burst.loadAddress).filter fun q => decide (p.tmp+2*u ≤ q ∧ q < p.tmp+4*u)

theorem loads_append (p : Bases) (u : ℕ) (xs ys : List Access) :
    idLoads p u (xs ++ ys) = idLoads p u xs ++ idLoads p u ys := by
  simp only [idLoads,List.filterMap_append,List.filter_append]

theorem round_idLoads (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool)
    (i : Fin u) (b n : ℕ) :
    idLoads p u (roundAccess p a side i b n) =
      (hit a side i b).out.map (dest p a side ∘ oldID side) := by
  have ht := sp.homeTmp
  have ft := sp.flagsTmp
  unfold apart at ht ft
  have := (count_mem p (a.addr i) (!(side i))).2
  have := (own_bounds p a side i).2
  rw [idLoads, round_loads, List.filter_append, List.filter_append, ← hit_dest]
  have range (q : ℕ) (hq : q ∈ (hit a side i b).out.map (dest p a side ∘ oldID side)) :
      p.tmp+2*u ≤ q ∧ q < p.tmp+4*u := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact dest_bounds r p side (oldID side t)
  rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (range q hq)),
    List.filter_eq_nil_iff.mpr (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [decide_eq_true_eq]
      omega),List.nil_append,List.filter_eq_nil_iff.mpr (fun q hq => by
      simp only [List.mem_singleton] at hq
      simp only [decide_eq_true_eq]
      omega), List.append_nil]

theorem remaining_loads (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool)
    (balance : k+j = u) (b n : ℕ) :
    idLoads p u (remaining p a side b n ((List.finRange u).drop k)) =
      (tail a side k b).out.map (dest p a side ∘ oldID side) := by
  induction j generalizing k b n with
  | zero =>
    have eq : k = u := by omega
    subst k
    rw [tail_end, List.drop_eq_nil_of_le List.length_finRange.le]
    cases b <;> rfl
  | succ j ih =>
    cases b with
    | zero => rw [tail_zero, remaining]; rfl
    | succ b =>
      have hk : k < u := by omega
      have step := tail_step a side ⟨k,hk⟩ b
      change tail a side k (b+1) = _ at step
      rw [Middle.suffix_cons hk, remaining, step]
      have skip (xs : List Access) : idLoads p u (.other :: xs) = idLoads p u xs := rfl
      simp only [skip,loads_append,round_idLoads sp r,ih (by omega : k+1+j = u),
        Report.step,List.map_append]
      rfl

theorem clear_loads (p : Bases) (u j : ℕ) : idLoads p u (Middle.clearing p j) = [] := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem schedule_loads (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool) :
    idLoads p u (schedule p a side B) =
      (rootPass a side B).out.map (dest p a side ∘ oldID side) := by
  have rest := remaining_loads sp r side (Nat.zero_add u) B 0
  rw [List.drop_zero,tail_start] at rest
  rw [schedule,loads_append, show idLoads p u (Middle.clearAccess p u) = [] from
    clear_loads p u (2*u),List.nil_append]
  exact rest

theorem idLoads_length (sp : Space w p u B) (r : Ranks a f) (side : Fin u → Bool) :
    (idLoads p u (schedule p a side B)).length = (rootPass a side B).partners := by
  rw [schedule_loads sp r, List.length_map, (rootPass_visits a side B).2.1]

end CVPRelease.RootPass
