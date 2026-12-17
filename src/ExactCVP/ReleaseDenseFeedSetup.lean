import ExactCVP.ReleaseDenseFeedPrepare

/-! # A single composable setup run, including all 39 clears -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory Program State run WellFormed space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (Checked Return window)
open FlagImage (Local)

variable {m n : ℕ} {d : Source m n} {o : Side} {u v : Memory}
  {P : Program} {s z : State}

theorem compose (a b c : Memory)
    (r : Checked d.width (Transfers.ops save) u a (Transfers.touched save))
    (q : Checked d.width advance a b {104})
    (p : Checked d.width (Transfers.ops (install o)) b c (Transfers.touched (install o)))
    (t : Checked d.width (zeroOps unusedRegs) c v (zeroWrites unusedRegs)) :
    Checked d.width (ops o) u v (writes o) := by
  have sub : Transfers.touched save ∪ {104} ∪ Transfers.touched (install o) ⊆ writes o :=
    Finset.subset_union_left
  have sub' : Transfers.touched save ∪ {104} ⊆ writes o :=
    Finset.Subset.trans Finset.subset_union_left sub
  exact (((r.enlarge (Finset.Subset.trans Finset.subset_union_left sub')).append
    (q.enlarge (Finset.Subset.trans Finset.subset_union_right sub'))).append
    (p.enlarge (Finset.Subset.trans Finset.subset_union_right sub))).append
    (t.enlarge Finset.subset_union_right)

theorem prepare (h : Input d u) (o : Side) :
    ∃ v, Checked d.width (ops o) u v (writes o) ∧ Ready d o u v := by
  have b := h.layout.bounds
  obtain ⟨a, r, load⟩ := Transfers.prepare save_valid (save_bounded h.words b)
  obtain ⟨a', q, saved⟩ := advance_checked h.words b r load
  obtain ⟨c, p, copied⟩ := Transfers.prepare (install_valid o) (saved.bounded b o)
  obtain ⟨v, t, zero⟩ := zero_checked unusedRegs d.width c
  have all := compose a a' c r q p t
  have low := (saved.install p copied).keep t
  have high (i : ℕ) (hi : 265 ≤ i) := all.frame i (high_safe o (by omega))
  have old := h.arrays.keep h.layout (fun i hi _ => high i hi)
  have fresh : Guest.Clean d.F v :=
    fun i hi => (high i (h.layout.high.trans hi)).trans (h.clean i hi)
  exact ⟨v, all, ⟨h.layout.gate h.dense o, old.resident fresh o low.ports, low.worker⟩,
    low.target, all.frame _ (anchor_safe o), fun i hi => zero i (zeroWrites_iff.mpr hi),
    high, old, fresh⟩

/-- This bound is the same quadratic in the original bit lengths at every
placement. The literal writes have no dependence on their old destinations. -/
def setupPrice (d : Source m n) := (28 + (d.width+12)^2)*66

theorem setup_runs (h : Input d u) (o : Side) :
    Runs (window d.width) (setup o) u 66 (writes o) (Ready d o u) ∧
    PrefixIn (setup o) u 66 (writes o) ∧
    Clear.blockCharge (ops o) u ≤ setupPrice d := by
  obtain ⟨v, r, out⟩ := prepare h o
  exact ⟨r.runs (ops_length o) out, (r.exactRun (ops_length o)).writes, r.price_le (ops_length o)⟩

structure SetupRun (d : Source m n) (o : Side) (P : Program) (s z : State) : Prop where
  path : Return P (ops o) d.width 66 (writes o) s z
  ready : Ready d o s.mem z.mem

theorem setup_placed (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (image o)) : ∃ z, SetupRun d o P s z := by
  obtain ⟨v, r, out⟩ := prepare h o
  rw [← fixed o s.pc] at site
  obtain ⟨z, mv, eq⟩ := r.placed (ops_length o) (size o) (by decide) rfl live site
  exact ⟨z, mv, eq.symm ▸ out⟩

namespace SetupRun
variable (r : SetupRun d o P s z)
include r

theorem localRun : Local P s z (setupPrice d) :=
  ⟨⟨66, Nat.le_mul_of_pos_left _ (by omega), r.path.run_eq⟩, r.path.paid, r.path.live⟩

theorem well : WellFormed z := (r.path.well_peak (by decide)).1

theorem contract :
    Runs (window d.width) (setup o) s.mem 66 (writes o) (fun u =>
      u = z.mem ∧ Ready d o s.mem u ∧ SameOutside (writes o) s.mem u) ∧
    PrefixIn (setup o) s.mem 66 (writes o) ∧
    run P 66 s = PMF.pure z ∧ z.pc = s.pc+66 ∧ z.halted = false ∧
    z.time = s.time + Clear.blockCharge (ops o) s.mem ∧
    z.time ≤ s.time + setupPrice d ∧ WellFormed z ∧
    z.peak ≤ max s.peak (space s.mem) + 2*setupPrice d ∧
    ∀ j ≤ 66, ∀ y ∈ (run P j s).support,
      SameOutside (writes o) s.mem y.mem ∧ y.mem 190 = s.mem 190 ∧
      (∀ i, 200 ≤ i → y.mem i = s.mem i) ∧ Guest.Clean d.F y.mem := by
  refine ⟨r.path.checked.runs r.path.len ⟨rfl, r.ready, r.path.frame⟩, r.path.written,
    r.path.run_eq, r.path.next, r.path.live, r.path.clock, r.path.paid,
    r.well, (r.path.well_peak (by decide)).2, ?_⟩
  intro j hj y hy
  have same := r.path.prefix_frame hj hy
  have high (i : ℕ) (hi : 200 ≤ i) := same i (high_safe o hi)
  refine ⟨same, same _ (anchor_safe o), high, ?_⟩
  intro i hi
  have hf : 200 ≤ d.F := by
    have := r.ready.input.layout.second.high
    have := r.ready.input.layout.first.high
    cases o <;> simp only [Source.gate, Side.pick] at * <;> omega
  rw [high i (hf.trans hi), ← r.path.frame i (high_safe o (hf.trans hi))]
  exact r.ready.clean i hi

end SetupRun

#print axioms prepare
#print axioms setup_runs
#print axioms setup_placed
#print axioms SetupRun.contract
end CVPRelease.DenseFeed
