import ExactCVP.ReleaseMiddleSort

/-! Boundary laws for the returning text. These include zero-length arrays,
one-sided streams, and repeated arrivals at a single address. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem empty_exact {a : Layout 0} {side : Fin 0 → Bool}
    (sp : Space w p 0) (data : Input p a side m) :
    Exact w middle m 13 regs (fun z => Result p a side z ∧ z 22 = 0) := by
  have h : (middlePass a side).out = [] := by
    simp [middlePass, midScan, Report.zero]
  have cost : ticks a side = 13 := by
    have := stores_le a side
    unfold ticks
    rw [h]
    simp [show stores a side = 0 by omega]
  have fr : footprint p a side = regs := by simp [footprint, writes, h]
  have run := middle_exact sp data
  rw [cost, fr] at run
  exact run.mono (Finset.Subset.refl _) (fun _ _ r => ⟨r, by simpa [h] using r.count⟩)

theorem empty_run {a : Layout 0} {side : Fin 0 → Bool}
    (sp : Space w p 0) (data : Input p a side m) :
    Runs w middle m 13 regs (fun z => Result p a side z ∧ z 22 = 0) :=
  (empty_exact sp data).runs

theorem no_pairs (a : Layout u) (same : ∀ i, side i = b) : (middlePass a side).out = [] := by
  have eq : a.Exact a.home := fun _ _ => Iff.rfl
  have valid := (middlePass_trace eq side).1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have legal := (valid.valid t ht).2
  have left := legal.left_side
  have right := legal.right_side
  rw [same] at left right
  exact Bool.false_ne_true (left.symm.trans right)

/-- In the one-sided case no output address is ever written. -/
theorem one_side_run (sp : Space w p u) (data : Input p a side m) (same : ∀ i, side i = b) :
    Runs w middle m (42*u+13) (regs ∪ rg p.tmp (2*u))
      (fun z => Result p a side z ∧ z 22 = 0 ∧ ∀ q < 3*u, z (p.out+q) = m (p.out+q)) := by
  have nil := no_pairs a same
  refine (middle_tight sp data).mono (by simp [footprint, writes, nil]) ?_ ?_
  · have := stores_le a side
    simp only [ticks, nil, List.length_nil]
    omega
  · intro z fr r
    exact ⟨r,by simpa [nil] using r.count,fun q hq => unused sp fr q (by simp [nil]) hq⟩

theorem one_home (same : ∀ i j, a.home i = a.home j) (side : Fin u → Bool) :
    (middlePass a side).out.length ≤ 1 := by
  have unique := middle_nodup a side
  rw [List.Nodup, List.pairwise_map] at unique
  generalize (middlePass a side).out = ps at *
  match ps with
  | [] | [_] => simp
  | x :: y :: _ =>
    exact False.elim ((List.pairwise_cons.mp unique).1 y List.mem_cons_self (same _ _))

theorem repeated_run (sp : Space w p u) (data : Input p a side m)
    (same : ∀ i j, a.home i = a.home j) :
    Runs w middle m (53*u+13) (footprint p a side)
      (fun z => Result p a side z ∧ (z 22 = 0 ∨ z 22 = 1)) := by
  refine (middle_run sp data).result ?_
  intro z _ r
  refine ⟨r,?_⟩
  rw [r.count]
  have := one_home same side
  omega

end CVPRelease.Middle
