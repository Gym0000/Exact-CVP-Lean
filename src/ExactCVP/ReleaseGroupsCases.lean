import ExactCVP.ReleaseGroupsSort

/-! Exact tables and tight footprints at both extremes of the group count. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

/-- Use an independently specified table to read off the exact output. -/
theorem groupIDs_of_partition (lay : Layout w src dst out f) (len : ys.length = u)
    (ordered : ys.Pairwise (fun i j => f i ≤ f j)) (input : Input m src dst out f ys)
    (expected : Partition f ys ys.length ds) :
    Runs w groupIDs m (29*u+6*ds.length+9) (writes out ds.length) (Result src dst out f ys ds) := by
  obtain ⟨actual, part, r⟩ := groupIDs_tight lay len ordered input
  rwa [part.unique expected] at r

theorem empty_run {f : Fin 0 → ℕ} (lay : Layout w src dst out f)
    (input : Input m src dst out f []) :
    Runs w groupIDs m 9 startup (Result src dst out f [] []) := by
  obtain ⟨ds, part, r⟩ := groupIDs_exact lay rfl .nil input
  rw [part.unique (.empty f [])] at r
  exact r

theorem one_group_run (lay : Layout w src dst out f) (len : ys.length = u)
    (input : Input m src dst out f ys) (pos : 0 < u) (same : ∀ i ∈ ys, f i = c) :
    Runs w groupIDs m (29*u+15) (writes out 1) (Result src dst out f ys [⟨c,0,u⟩]) := by
  have ordered : ys.Pairwise (fun i j => f i ≤ f j) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    rw [same _ (List.getElem_mem hi), same _ (List.getElem_mem hj)]
  have h : Partition f ys ys.length [⟨c,0,u⟩] := by
    have part := (Partition.empty f ys).push (c := c) pos len.ge (by simp)
      (fun _ hj _ _ => same _ (List.getElem_mem hj))
    rw [len]
    exact part
  exact groupIDs_of_partition lay len ordered input h

/-- Expected output in the strictly increasing case. -/
def singletons (f : Fin u → ℕ) (ys : List (Fin u)) : List Desc :=
  List.ofFn fun i : Fin ys.length => ⟨f (ys.get i), i.val, 1⟩

theorem singletons_partition (strict : ys.Pairwise (fun i j => f i < f j)) :
    Partition f ys ys.length (singletons f ys) := by
  have len : (singletons f ys).length = ys.length := List.length_ofFn
  have prefixPart (l : ℕ) (hl : l ≤ ys.length) :
      Partition f ys l ((singletons f ys).take l) := by
    induction l with
    | zero => simpa using Partition.empty f ys
    | succ l ih =>
      have lt : l < ys.length := hl
      have lt' : l < (singletons f ys).length := by omega
      have low : ∀ d ∈ (singletons f ys).take l, d.key < f ys[l] := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        simp only [List.length_take, len] at hi
        rw [List.getElem_take]
        simp only [singletons, List.getElem_ofFn, List.get_eq_getElem]
        exact List.pairwise_iff_getElem.mp strict i l (by omega) lt (by omega)
      have step := Segment.beginRun (ih lt.le) lt low
      rw [List.take_add_one, List.getElem?_eq_getElem lt']
      have here : (singletons f ys)[l] = ⟨f ys[l],l,1⟩ := by simp [singletons]
      simpa only [here, Option.toList_some, Nat.add_sub_cancel_left] using step.finish
  simpa [List.take_of_length_le len.le] using prefixPart ys.length le_rfl

theorem distinct_run (lay : Layout w src dst out f) (len : ys.length = u)
    (input : Input m src dst out f ys) (strict : ys.Pairwise (fun i j => f i < f j)) :
    Runs w groupIDs m (35*u+9) (writes out u) (Result src dst out f ys (singletons f ys)) := by
  have ordered : ys.Pairwise (fun i j => f i ≤ f j) := strict.imp (fun h => le_of_lt h)
  have r := groupIDs_of_partition lay len ordered input (singletons_partition strict)
  have size : (singletons f ys).length = u := List.length_ofFn.trans len
  rwa [size, show 29*u+6*u+9 = 35*u+9 by omega] at r

end CVPRelease.Groups
