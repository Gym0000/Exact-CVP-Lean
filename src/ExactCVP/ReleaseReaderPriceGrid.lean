import ExactCVP.ReleaseReaderPriceHistory

/-!
# From the public input to the scheduled trials

The cold request uses the unshifted target. The two warm calls use
separate histories, the same label and the same ordered pair of scales.
All three are priced at the length of the original CVP encoding.
-/

namespace CVPRelease.ReaderPrice

open Spec (Basis cvpBits)
open Spine (Frame)
open SpineLaw (Rows History confidence joint finalTable)
open SpineBudget (Original backwards basis)
open RecPlan (fair)
open Greedy (Tapes)
open CVP.Parameters (Schedule cold hot labels table)
open ActualTags (queries tolerance)
open FreshForest (reader)

variable {p n d a L : ℕ} {A B : Basis p n} {t : Fin p → ℚ} {Q u v margin : ℚ}
    {c : Schedule} {h : History}

/-- Forward order of the frames used to index a history. -/
def frames (A : Basis p n) (Q : ℚ) := Spine.plan (Projector.squares A) Q n

/-- The same numerical allowance applies before a draw, at every live
prefix, and simultaneously to all the readers on one realized path. -/
structure Trial (A : Basis p n) (t : Fin p → ℚ) (Q margin : ℚ) (d a L : ℕ) : Prop where
  source : Original A t Q margin d a L (backwards A Q)
  original : ∀ C ∈ (RecPlan.build fair n (confidence n) A t Q).support, ∀ addr : ℕ,
    let x := SpineBudget.original A Q d a addr
    let j := rootJob A t Q a addr source.split
    let xs := rootRows A Q source.split C
    Priced L j xs ∧ ∀ ne : 0 < xs.length,
      let q := reader x j.basis j.target j.Q xs ne
      HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L
  auxiliary : ∀ (i : ℕ) (g : Frame n), (frames A Q)[i]? = some g →
    ∀ z ∈ (finalTable fair A t (confidence n) ((frames A Q).drop i).reverse).support, ∀ addr : ℕ,
    let x := ForestArgs.emitArgs n g.cols g.result.index addr
    let j := auxJob A t g addr
    let xs := auxRows A g z
    Priced L j xs ∧ ∀ ne : 0 < xs.length,
      let q := reader x j.basis j.target j.Q xs ne
      HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L
  histories : ∀ h ∈ (joint fair A t (confidence n) (backwards A Q)).support,
    OnHistory A t Q d a L (frames A Q) h

theorem trial (cert : Original A t Q margin d a L (backwards A Q)) :
    Trial A t Q margin d a L := by
  refine ⟨cert,?_,?_,fun _ mem => history cert mem⟩
  · intro C mem addr
    have s := (original cert cert.split mem addr).1
    exact ⟨s,s.both⟩
  · intro i g frame z mem addr
    have s := (auxiliary (fs := frames A Q) cert ⟨frame,mem⟩ addr).1
    exact ⟨s,s.both⟩

/-- One actual cold position. Greedy tapes can be chosen adversarially. -/
theorem cold_trial (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (mem : u ∈ GridSolve.positions (basis B x) (cold c n)) :
    Trial (basis B x) t u RationalChart.Exact.zero (cold c n) (n-labels c n)
      (cvpBits B t).length :=
  trial (SpineBudget.replay_filtered full t x mem (n-labels c n)).1

/-- Either shifted target at any retained hot position. The first
scale is allowed to be any grid entry, even if it exceeds the second. -/
theorem warm_trials (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (hu : u ∈ GridSolve.widths (basis B x))
    (hv : v ∈ GridSolve.positions (basis B x) (hot c n)) (w : Fin n → Bool) :
    let A := basis B x
    let L := (cvpBits B t).length
    Trial A (queries A t w).1 v (tolerance c n u) (hot c n) (table n) L ∧
    Trial A (queries A t w).2 v (tolerance c n u) (hot c n) (table n) L := by
  obtain ⟨left,right⟩ := (SpineBudget.replay_filtered full t x hv (table n)).2 c w u hu
  exact ⟨trial left,trial right⟩

/-- Specialize directly on the actual support of one cold history. -/
theorem cold_history (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (hu : u ∈ GridSolve.positions (basis B x) (cold c n))
    (mem : h ∈ (joint fair (basis B x) t (confidence n) (backwards (basis B x) u)).support) :
    let A := basis B x
    OnHistory A t u (cold c n) (n-labels c n) (cvpBits B t).length (frames A u) h :=
  (cold_trial full t x hu).histories h mem

/-- Each orientation quantifies over its own history. No common outcome,
positive success probability or favorable label is required. -/
theorem warm_histories (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (hu : u ∈ GridSolve.positions (basis B x) (cold c n))
    (hv : v ∈ GridSolve.positions (basis B x) (hot c n)) (w : Fin n → Bool) :
    let A := basis B x
    let L := (cvpBits B t).length
    let all := fun y => ∀ h ∈ (joint fair A y (confidence n) (backwards A v)).support,
      OnHistory A y v (hot c n) (table n) L (frames A v) h
    all (queries A t w).1 ∧ all (queries A t w).2 := by
  obtain ⟨left,right⟩ := warm_trials full t x (List.mem_filter.mp hu).1 hv w
  exact ⟨left.histories,right.histories⟩

/-- Exact support transfer to the public list program, with arbitrary
movement data. Keep the unconditioned history and the original roots
that actually gave rise to this result. -/
theorem Trial.given_iff (s : Trial A t Q margin d a L) (us zs : Rows n) :
    zs ∈ (ListProgram.given A t Q margin fair d a 4 us).support ↔
      ∃ h roots, OnHistory A t Q d a L (frames A Q) h ∧
        (h,roots) ∈ (SpineBudget.request fair s.source.split A t Q a (backwards A Q)).support ∧
        ListProgram.finish A t Q margin d a 4 (us,roots) = zs := by
  rw [s.source.given_iff us margin]
  constructor
  · rintro ⟨old,roots,mem,eq⟩
    exact ⟨old,roots,s.histories old ((SpineBudget.request_iff _).mp mem).1,mem,eq⟩
  · rintro ⟨old,roots,_,mem,eq⟩
    exact ⟨old,roots,mem,eq⟩

#print axioms frames
#print axioms trial
#print axioms cold_trial
#print axioms warm_trials
#print axioms cold_history
#print axioms warm_histories
#print axioms Trial.given_iff

end CVPRelease.ReaderPrice
