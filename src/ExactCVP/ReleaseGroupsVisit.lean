import ExactCVP.ReleaseGroupsFront

/-! One iteration with its actual write addresses. The positive branch costs
six additional steps, independently of the size of the key gap. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

variable {p e g : ℕ}

theorem choose_run (lay : Layout w src dst out f) (len : ys.length = u)
    (data : Input m src dst out f ys) (pos : Position k j m) (hk : k < ys.length)
    (hn : n ≤ k) (h : Decision m out k n a (f ys[k]) p e g ds) :
    Runs w choose m (8+(3+6*(ds.length+1-n))) regs
      (fun s => Input s src dst out f ys ∧ Position k j s ∧ Table s out ds ∧
        Selected ds.length a (f ys[k]) s) := by
  have r : Runs w choose m (8+(3+6*(ds.length+1-n))) (readRegs ∪ branchRegs)
      (Selected ds.length a (f ys[k])) := by
    apply (inspect_run lay len data hk pos h.gap h.prev h.seen).seq
    rintro s fr ⟨key, guard⟩
    have idx := (fr _ (by simp [readRegs])).trans pos.idx
    have unit := (fr _ (by simp [readRegs])).trans pos.unit
    have count := (fr _ (by simp [readRegs])).trans h.count
    rcases h.choice with ⟨zero, eq, start⟩ | ⟨yes, eq, rfl⟩
    · have hz : s 27 = 0 := by omega
      refine (branch_off lay.room hz).mono (by simp [branchRegs]) (by omega) ?_
      intro v fv hv
      have same (i : ℕ) (hi : i ≠ 256) : v i = s i := fv _ (by simp [show ctl = 256 from rfl, hi])
      exact ⟨(same _ (by decide)).trans (by rwa [← eq]),
        (same _ (by decide)).trans ((fr _ (by simp [readRegs])).trans start),
        (same _ (by decide)).trans key, hv⟩
    · have wide : bits (s 27) ≤ (w.env 0).width := by
        rw [guard]
        exact h.gap.width lay.room (lay.keys _)
      have lt := lay.count
      have r := branch_on lay.room (by omega) hn idx unit count (by omega) wide
      refine r.mono (Finset.Subset.refl _) (by omega) ?_
      rintro v fv ⟨num, start, zero⟩
      exact ⟨by rwa [← eq], start,
        (fv _ (by simp [branchRegs, show ctl = 256 from rfl])).trans key, zero⟩
  have sub : readRegs ∪ branchRegs ⊆ regs := Finset.union_subset read_sub branch_sub
  refine r.mono sub le_rfl ?_
  intro s fr sel
  refine ⟨data.frame lay len (fr.mono (sub.trans regs_sub)), pos.keep fr ?_,
    h.table.keep lay.tableHigh (fr.mono sub), sel⟩
  intro i hi
  simp only [readRegs, branchRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    show ctl = 256 from rfl]
  omega

theorem record_next_run (lay : Layout w src dst out f) (len : ys.length = u)
    (hk : k < u) (hj : j < u) (data : Input m src dst out f ys) (pos : Position k (j+1) m)
    (seg : Segment f ys (k+1) a c ds) (wc : c.size ≤ (w.env 0).width)
    (table : Table m out ds) (sel : Selected ds.length a c m) :
    Runs w (.seq record (block Radix.nextOps)) m (13+2) (writes out (ds.length+1))
      (StateAt src dst out f ys (k+1) j (ds.length+1)) := by
  have low := lay.tableHigh
  have size := seg.closed.count
  have posA := seg.positive
  have space : ds.length+1 ≤ u := by omega
  have put := record_run lay hk (by omega) (by omega) wc data.table pos sel
  refine (put.mono touch_sub le_rfl
    (next := fun s => Input s src dst out f ys ∧ Position k (j+1) s ∧
      Front out f ys (k+1) (ds.length+1) s) ?_).seq_same ?_
  · rintro v fr ⟨triple,last⟩
    have avoid (i : ℕ) (hi : i ≤ 23) : i ∉ touch (out+3*ds.length) := by
      simp only [touch, Finset.mem_union, mem_rg]
      omega
    have kept := table.frame low (fr.mono touch_small)
    exact ⟨data.frame lay len (fr.mono (touch_sub.trans (writes_mono space))),
      pos.keep fr (by intro i hi; exact avoid i (by omega)),
      .active seg (kept.append triple) ((fr _ (avoid _ (by decide))).trans sel.count) last⟩
  · rintro v _ ⟨input, here, front⟩
    have next := Radix.next_run lay.room (hk.trans_le lay.count) (hj.trans_le lay.count)
      here.idx here.rem here.unit
    refine next.mono (motion_sub.trans regs_sub) le_rfl ?_
    rintro s fr ⟨idx,rem,unit⟩
    exact ⟨input.frame lay len (fr.mono (motion_sub.trans regs_sub)), ⟨idx,rem,unit⟩,
      front.move low fr⟩

/-- The new count determines both the charged branch and the footprint. -/
theorem visit_run (lay : Layout w src dst out f) (len : ys.length = u)
    (sorted : ys.Pairwise (fun i j => f i ≤ f j)) (balance : k+(j+1) = u)
    (s : StateAt src dst out f ys k (j+1) n m) :
    ∃ l, n ≤ l ∧ l ≤ k+1 ∧
      Runs w visit m (26+6*(l-n)) (writes out l) (StateAt src dst out f ys (k+1) j l) := by
  have hk : k < ys.length := by omega
  obtain ⟨ds,a,p,e,g,seg,h⟩ := s.front.decideRow sorted hk
  obtain ⟨old,eq,part,_⟩ := s.front.finish
  have hn : n ≤ k := eq ▸ part.count
  have lo : n ≤ ds.length+1 := by
    have := h.choice
    omega
  have hi : ds.length+1 ≤ k+1 := by
    have := seg.closed.count
    have := seg.positive
    omega
  refine ⟨ds.length+1, lo, hi, ?_⟩
  rw [show 26+6*(ds.length+1-n) = (8+(3+6*(ds.length+1-n)))+(13+2) by omega]
  have first := choose_run lay len s.data s.pos hk hn h
  apply (first.mono regs_sub le_rfl (fun _ _ a => a)).seq_same
  rintro v _ ⟨input, pos, table, sel⟩
  exact record_next_run lay len (by omega) (by omega) input pos seg (lay.keys _) table sel

end CVPRelease.Groups
