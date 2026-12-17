import ExactCVP.ReleaseLeafPortsBlocks

/-! # Exact fuel, single-load trace and the generic register contract -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

namespace Params

variable {x : Params} {tab : Suffix.Table x.N} {m : Memory}

/-- The two instructions following the only load consume its value
and initialize the accumulator, even when the value is one. -/
theorem measure_path (b : x.Fit) (ne : 0 < x.N) (pos : 0 < Suffix.total tab)
    (s : x.Static m) (cells : PickRow.Cumulative tab x.a.sums m) :
    let T := Suffix.total tab
    ∃ u, Ticket.Path (x.W T) PickTicket.writes measure m u
        (5+(1+(7*Nat.clog 2 T+3))) (x.reads T) ∧
      u 204 = (T : ℤ) ∧ u 21 = (Nat.clog 2 T : ℤ) := by
  intro T
  have table : PickTicket.Table m x.a.sums (Suffix.lookup tab) :=
    ⟨s.sums, s.children, (PickRow.cumulative_iff tab).mp cells⟩
  have wt : T.size ≤ (x.W T).width := by change T.size ≤ x.width T; unfold width; omega
  have bounds : PickTicket.Bounds (x.W T) x.a.sums x.N x.a.free 0 T :=
    PickTicket.Bounds.of_high b.sums (lt_trans (by decide) b.high) b.last
      (by rw [zero_mul, Nat.add_zero]; exact le_rfl) wt (Nat.zero_le _)
  obtain ⟨v,f,mass,pred⟩ := PickTicket.fetch_path ne pos bounds table
  have wide : (T-1).size ≤ ((x.W T).env 0).width :=
    PickTicket.data_nat ((Nat.size_le_size (Nat.sub_le ..)).trans wt)
  obtain ⟨u,g,width⟩ := PickTicket.size_path bounds.room wide pred
  rw [PickTicket.size_pred pos] at g width
  exact ⟨u, f.seq (Lookup.widenPath g PickTicket.size_sub),
    (g.frame 204 (by decide)).trans mass, width⟩

theorem path (b : x.Fit) (ne : 0 < x.N) (pos : 0 < Suffix.total tab)
    (h : x.Regs m) (cells : PickRow.Cumulative tab x.a.sums m) :
    let T := Suffix.total tab
    ∃ u, Ticket.Path (x.W T) writes text m u (ticks T) (x.reads T) ∧ x.Output T u := by
  intro T
  have sub₁ : headWrites ⊆ writes := Finset.subset_union_left.trans Finset.subset_union_left
  have sub₂ : PickTicket.writes ⊆ writes :=
    Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨v,f,stat⟩ := head_path b h T
  have keep : PickRow.Cumulative tab x.a.sums v :=
    fun i => (f.frame.mono sub₁ _ (high_out (b.sums.trans_le (Nat.le_add_right ..)))).trans (cells i)
  obtain ⟨y,g,mass,log⟩ := measure_path b ne pos stat keep
  have hy := h.frame ((f.frame.union_trans g.frame).mono Finset.subset_union_left)
  have sy := stat.frame (g.frame.mono Finset.subset_union_left)
  obtain ⟨u,e,result⟩ := finish_path b pos hy sy log
  refine ⟨u, ?_, stat.frame (g.frame.union_trans e.frame), result,
    h.frame ((f.frame.union_trans g.frame).union_trans e.frame),
    (e.frame 204 (by decide)).trans mass, (e.frame 21 (by decide)).trans log⟩
  rw [show ticks T = 9+((5+(1+(7*Nat.clog 2 T+3)))+11) by unfold ticks; omega]
  exact (Lookup.widenPath f sub₁).seq
    ((Lookup.widenPath g sub₂).seq (Lookup.widenPath e Finset.subset_union_right))

theorem runs (b : x.Fit) (ne : 0 < x.N) (pos : 0 < Suffix.total tab)
    (h : x.Regs m) (cells : PickRow.Cumulative tab x.a.sums m) :
    let T := Suffix.total tab
    Runs (x.W T) text m (ticks T) writes (x.Output T) := by
  obtain ⟨_,f,out⟩ := path b ne pos h cells
  exact f.runs le_rfl out

end Params

#print axioms Params.measure_path
#print axioms Params.path
#print axioms Params.runs

end CVPRelease.LeafPorts
