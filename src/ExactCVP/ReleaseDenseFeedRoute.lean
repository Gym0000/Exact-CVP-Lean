import ExactCVP.ReleaseDenseFeedSetup

/-!
# Preservation across the real GroupEntry arms

The published routing relation records the group bank and the high
memory. Here the same two arms also carry a frame for the external
anchor and for every register cleared by the adapter.
-/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (State Memory Program)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.GroupGate (Data Outcome)
open ScheduleRAM (Checked window wide budget)
open FlagImage (Local Stage)
open SmallDispatch (branch branchFee)

def Held (i : ℕ) : Prop :=
  (100 ≤ i ∧ i ≤ 131) ∨ Unused i ∨ i = 182 ∨ i = 190

variable {m n i k endPC : ℕ} {D : Data m n} {a : D.Draw} {P : Program}
    {s v y z : State}

theorem boot_safe (h : Held i) : i ∉ Transfers.touched GroupBoot.links := by
  have loc : ∀ i ∈ GroupBoot.links.map Transfers.dest,
      (132 ≤ i ∧ i ≤ 135) ∨ (165 ≤ i ∧ i ≤ 181) ∨ (183 ≤ i ∧ i ≤ 188) := by
    unfold GroupBoot.links
    decide
  unfold Held Unused at h
  simp only [Transfers.touched, Finset.mem_insert, Transfers.writes, List.mem_toFinset]
  rintro (rfl | hit)
  · omega
  · have := loc i hit
    omega

theorem abort_safe (h : Held i) : i ∉ GroupAbort.writes := by
  unfold Held Unused at h
  simp only [GroupAbort.writes, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The same early rejection as GroupAbort.early, retaining the exact
frame of the reset block before the jump to the caller. -/
theorem abort (l : GroupGate.Layout D) (o : Outcome D P s a v k)
    (mem : y.mem = v.mem) (live : y.halted = false)
    (site : Guest.Placed P y.pc (GroupAbort.first endPC y.pc)) :
    ∃ z, Local P y z (GroupAbort.earlyPrice D endPC) ∧
      GroupAbort.Cleared endPC (GroupAbort.stop D) v z ∧
      ∀ j, Held j → z.mem j = v.mem j := by
  have cap := GroupAbort.size l a
  have base : y.mem 253 = (D.base : ℤ) := mem.symm ▸ o.output.base
  have quota : y.mem 102 = (D.Q : ℤ) := mem.symm ▸ o.frame.worker.quota
  have fit {x : ℕ} (hx : x ≤ GroupAbort.stop D) := wide ((Nat.size_le_size hx).trans cap)
  have b := fit (x := D.base) (by unfold GroupAbort.stop; omega)
  have q := fit (x := D.Q) (by unfold GroupAbort.stop; omega)
  have sum : LinftySVP.Algorithm.bits ((D.base : ℤ)+D.Q) ≤
      ((window (D.scale+2)).env 0).width := by
    rw [← Nat.cast_add]
    exact fit (x := D.base + D.Q) (Nat.le_add_right ..)
  have checked : Checked (D.scale+2) GroupAbort.reset y.mem
      (evalBlock GroupAbort.reset y.mem) GroupAbort.writes := by
    constructor
    · simp [GroupAbort.reset, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        instruction, eval, operands, memoryAddresses, Finsupp.update_apply, base, quota, b, q, sum]
      simp [window]
    · simp [GroupAbort.reset, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
        writeAddress, GroupAbort.writes]
    · rfl
  unfold GroupAbort.first at site
  obtain ⟨u, r, eq⟩ := checked.placed (n := 6) rfl rfl (by decide) rfl live
    (Compile.placed_left site)
  have done : u.mem 173 = (GroupAbort.stop D : ℤ) ∧ u.mem 183 = 0 ∧
      u.mem 184 = 0 ∧ u.mem 185 = 0 := by
    simp [eq, GroupAbort.reset, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      eval, Finsupp.update_apply, base, quota, GroupAbort.stop]
  have step : Local P y u (budget 6 (D.scale+2)).time :=
    ⟨⟨6, Nat.le_mul_of_pos_left _ (by omega), r.run_eq⟩, r.paid, r.live⟩
  have fetch : P[u.pc]? = some (.jmpPos 173 endPC) := by
    rw [r.next]
    exact Compile.placed_right site 0 (by simp)
  obtain ⟨z, jump, same, pc⟩ := branch 173 (by decide) done.1 cap r.live fetch
  have pos : 0 < GroupAbort.stop D := by have := D.past; unfold GroupAbort.stop; omega
  rw [ite_eq_left pos] at pc
  have frame (j : ℕ) (hj : j ∉ GroupAbort.writes) : z.mem j = v.mem j := by
    rw [same, r.frame j hj, mem]
  exact ⟨z, step.join jump, ⟨pc, same.symm ▸ done.1, same.symm ▸ done.2.1,
    same.symm ▸ done.2.2.1, same.symm ▸ done.2.2.2,
    fun j hj => frame j (by simp [GroupAbort.writes]; omega)⟩,
    fun j hj => frame j (abort_safe hj)⟩

structure Routed (D : Data m n) (P : Program) (s : State) (endPC : ℕ)
    (a : D.Draw) (z : State) : Prop where
  route : GroupEntry.Routed D P s endPC a z
  held : ∀ i, Held i → z.mem i = s.mem i

theorem enlarge {b c : ℕ} (r : Local P s z b) (le : b ≤ c) : Local P s z c := by
  obtain ⟨j, hj, path⟩ := r.run
  exact ⟨⟨j, hj.trans le, path⟩, r.time.trans (Nat.add_le_add_left le _), r.live⟩

theorem choose (l : GroupGate.Layout D) (o : Outcome D P s a v k)
    (here : Guest.Placed P (s.pc+770) (GroupEntry.arms s.pc endPC)) :
    ∃ z, Local P v z (GroupEntry.overhead D s.pc endPC) ∧ Routed D P s endPC a z := by
  unfold GroupEntry.arms at here
  have fetch : P[v.pc]? = some (.jmpPos 250 (s.pc+778)) := by
    rw [o.pc]
    exact Compile.placed_left here 0 (by simp [GroupEntry.test])
  have next := Compile.placed_right here
  rw [show (GroupEntry.test s.pc).length = 1 by rfl,
    show s.pc+770+1 = s.pc+771 by rfl] at next
  have flag : v.mem 250 = ((if D.Pass a then 1 else 0 : ℕ) : ℤ) := by
    rw [o.output.bit]
    split <;> rfl
  have bit : (if D.Pass a then 1 else 0 : ℕ).size ≤ 1 := by split <;> decide
  obtain ⟨y, jump, mem, dest⟩ := branch 250 (by decide) flag bit o.live fetch
  have kept (j : ℕ) (hj : Held j) : v.mem j = s.mem j := by
    unfold Held Unused at hj
    exact o.frame.saved j (by omega) (by omega)
  by_cases ok : D.Pass a
  · rw [ite_eq_left ok, ite_eq_left (by decide)] at dest
    have atBoot := Compile.placed_right next
    rw [GroupAbort.first_length, show s.pc+771+7 = s.pc+778 by rfl, ← dest] at atBoot
    have b : Transfers.bounded GroupBoot.links (GroupBoot.width D) y.mem := by
      rw [mem]
      exact GroupBoot.bounded l o ok
    obtain ⟨z, r, step, copy⟩ := Transfers.execute GroupBoot.valid b jump.live atBoot
    have same (j : ℕ) (hj : Held j) : z.mem j = s.mem j := by
      rw [r.frame j (boot_safe hj), mem, kept j hj]
    have pc : z.pc = s.pc+806 := by rw [r.next, dest]; rfl
    rw [mem] at copy
    have fee : Local P y z (GroupBoot.fee D) := step
    refine ⟨z, jump.join (enlarge fee (Nat.le_add_right ..)), .inl ⟨ok, pc, r.live,
      GroupBoot.load o ok copy, same _ (.inr (.inr (.inl rfl))), ⟨v, k, o, ?_⟩⟩, same⟩
    intro j hj
    rw [r.frame j (GroupBoot.high hj), mem]
  · rw [ite_eq_right ok, ite_eq_right (by decide), o.pc] at dest
    obtain ⟨z, step, out, frame⟩ := abort l o mem jump.live
      (endPC := endPC) (by rw [dest]; exact Compile.placed_left next)
    exact ⟨z, jump.join (enlarge step (Nat.le_add_left ..)), .inr ⟨ok, step.live, v, k, o, out⟩,
      fun j hj => (frame j hj).trans (kept j hj)⟩

/-- A strengthening of the GroupEntry stage at its own relocated PC.
Each supported exit retains its original routed certificate. -/
theorem groupEntry (h : GroupGate.Input D s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (GroupEntry.program endPC s.pc)) :
    ∃ μ, Stage P s (GroupEntry.pre D P s + GroupEntry.overhead D s.pc endPC)
      (Truncate.uniform D.Draw) (Routed D P s endPC) μ := by
  unfold GroupEntry.program at site
  obtain ⟨ν, t⟩ := GroupGate.joint h live (Compile.placed_left site)
  have main : Stage P s (GroupEntry.pre D P s) (Truncate.uniform D.Draw)
      (fun a v => ∃ k, Outcome D P s a v k) ν := by
    refine ⟨t.segment.weaken (Nat.le_add_right ..), t.uniform, ?_⟩
    intro x hx
    have o := t.supported x hx
    exact ⟨⟨_, o⟩, o.time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩
  have right := Compile.placed_right site
  rw [GroupGate.joint_length] at right
  obtain ⟨μ, total⟩ := main.next (after := Routed D P s endPC)
    (c := GroupEntry.overhead D s.pc endPC) id
    (fun _ _ h' => choose h.layout h'.choose_spec right)
  rw [PMF.map_id] at total
  exact ⟨μ, total⟩

#print axioms abort
#print axioms choose
#print axioms groupEntry
end CVPRelease.DenseFeed
