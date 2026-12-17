import ExactCVP.ReleaseGroupsVisit

/-! Compose the actual loop paths while retaining the final number of
descriptors in the footprint. This also protects every unused output word
at every intermediate instruction. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

/-- The ID and key arrays and the four argument registers survive. The
table starts at the supplied pointer and register 22 returns its size. -/
structure Result (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) (ds : List Desc)
    (m : Memory) : Prop where
  saved : Input m src dst out f ys
  pos : Position u 0 m
  ctrl : m ctl = 1
  count : m 22 = (ds.length : ℤ)
  scratch : Scratch out ds m
  table : Table m out ds
  partition : Partition f ys ys.length ds

theorem Result.size (h : Result src dst out f ys ds m) (len : ys.length = u) : ds.length ≤ u :=
  h.partition.count.trans len.le

/-- From a partial table, the remaining per-row cost is 29, plus six
for each new group and three for the final exit. -/
theorem loop_run (lay : Layout w src dst out f) (len : ys.length = u)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (balance : k+j = u)
    (s : StateAt src dst out f ys k j n m) :
    ∃ ds, n ≤ ds.length ∧ Partition f ys ys.length ds ∧
      Runs w (.whilePos r[21] visit) m (29*j+6*(ds.length-n)+3) (footprint out ds.length)
        (Result src dst out f ys ds) := by
  have ctrl (l : ℕ) : ctl ∈ footprint out l := startup_footprint (by simp [startup])
  induction j generalizing k n m with
  | zero =>
    have eq : k = u := by omega
    subst k
    have last := s.ctrl lay len
    obtain ⟨ds, num, part, table, count, scratch⟩ := last.front.finish
    have full : Partition f ys ys.length ds := by rwa [len]
    have no : ¬0 < m (r[21] : Fin 256).val := by
      change ¬0 < m 21
      rw [s.pos.rem]
      simp
    have wide : bits (m (r[21] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 21) ≤ _
      rw [s.pos.rem]
      exact Nat.zero_le _
    exact ⟨ds, num.ge, full, _, 3, Steps.whileDone no lay.room wide, by omega,
      ⟨last.data, last.pos, by simp, by rwa [num], scratch, table, full⟩,
      (SameOutside.refl _ m).update (ctrl _) 1, prefixIn_whileDone no (ctrl _)⟩
  | succ j ih =>
    obtain ⟨l, increase, _, v, t, body, cost, next, fr, pre⟩ := visit_run lay len sorted balance s
    obtain ⟨ds, tailBound, part, z, t', path, rest, value, fr', pre'⟩ :=
      ih (by omega : k+1+j = u) (next.ctrl lay len)
    have yes : 0 < m (r[21] : Fin 256).val := by
      change 0 < m 21
      rw [s.pos.rem]
      omega
    have wide : bits (m (r[21] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 21) ≤ _
      rw [s.pos.rem]
      exact address_word ((show j+1 ≤ u by omega).trans lay.count)
    have nz : ds.length ≠ 0 := by
      obtain ⟨d,hd,_⟩ := part.cover 0 (by omega)
      exact List.length_pos_of_mem hd |>.ne'
    have sub : writes out l ⊆ footprint out ds.length := by
      rw [footprint, ite_eq_right nz]
      exact writes_mono tailBound
    exact ⟨ds, increase.trans tailBound, part, z, _, Steps.whileMore yes lay.room wide body path,
      by omega, value, ((fr.mono sub).update (ctrl _) 1).trans fr',
      prefixIn_whileMore yes (ctrl _) body (prefixIn_mono pre sub) pre'⟩

/-- The actual write prefix and final frame use only the occupied triples.
The descriptor list is obtained existentially from the loop proof. -/
theorem groupIDs_exact (lay : Layout w src dst out f) (len : ys.length = u)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (input : Input m src dst out f ys) :
    ∃ ds, Partition f ys ys.length ds ∧
      Runs w groupIDs m (29*u+6*ds.length+9) (footprint out ds.length)
        (Result src dst out f ys ds) := by
  obtain ⟨v,t,start,cost,⟨pos,count,prev,seen⟩,fr,pre⟩ := setup_run lay.room lay.count input.rows
  have init : StateAt src dst out f ys 0 u 0 v :=
    ⟨input.frame lay len (fr.mono (startup_sub.trans regs_sub)), pos, .empty count prev seen⟩
  obtain ⟨ds,_,part,z,t',path,rest,value,fr',pre'⟩ :=
    loop_run lay len sorted (Nat.zero_add u) init
  have sub : startup ∪ footprint out ds.length ⊆ footprint out ds.length :=
    Finset.union_subset startup_footprint (Finset.Subset.refl _)
  exact ⟨ds, part, z, _, start.seq path, by omega, value, (fr.mono startup_footprint).trans fr',
    prefixIn_mono (prefixIn_seq start pre pre') sub⟩

/-- Uniform scratch bank and a descriptor region sized by the returned count. -/
theorem groupIDs_tight (lay : Layout w src dst out f) (len : ys.length = u)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (input : Input m src dst out f ys) :
    ∃ ds, Partition f ys ys.length ds ∧
      Runs w groupIDs m (29*u+6*ds.length+9) (writes out ds.length)
        (Result src dst out f ys ds) := by
  obtain ⟨ds,part,r⟩ := groupIDs_exact lay len sorted input
  exact ⟨ds, part, r.mono footprint_sub le_rfl (fun _ _ h => h)⟩

/-- Fixed-budget interface for callers that reserve three words per input ID. -/
theorem groupIDs_run (lay : Layout w src dst out f) (len : ys.length = u)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (input : Input m src dst out f ys) :
    Runs w groupIDs m (35*u+9) (writes out u)
      (fun v => ∃ ds, Result src dst out f ys ds v ∧ SameOutside (footprint out ds.length) m v) := by
  obtain ⟨ds, part, r⟩ := groupIDs_exact lay len sorted input
  have h := part.count.trans len.le
  exact r.mono (footprint_sub.trans (writes_mono h)) (by omega) (fun _ fr value => ⟨ds,value,fr⟩)

theorem unused {i : ℕ} (high : 256 < out) (fr : SameOutside (writes out n) m v)
    (hi : 3*n ≤ i) : v (out+i) = m (out+i) :=
  fr _ (by rw [mem_writes]; omega)

end CVPRelease.Groups
