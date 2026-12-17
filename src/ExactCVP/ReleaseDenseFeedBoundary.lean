import ExactCVP.ReleaseDenseFeedFixtures

/-! # Physical boundary runs at the two different guards -/

namespace CVPRelease.DenseFeed.Test
open LinftySVP.Algorithm (State Program run)
open GroupGate (Data)
open GroupGate.Test (zeroDraw)

variable {m n endPC : ℕ} {d : Source m n} {o : Side} {P : Program} {s : State}

/-- A singleton first list requests no bits. The deterministic equality
covers the entire run, including the actual GroupEntry branch. -/
theorem singleton (h : Input d s.mem) (one : (d.gate o).u = 1)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program o endPC s.pc)) :
    ∃ t z k, SetupRun d o P s t ∧ run P k s = PMF.pure z ∧
      Arrived d o P s t endPC (zeroDraw (d.gate o)) z ∧
      k ≤ price d P.length endPC ∧ z.time ≤ s.time + price d P.length endPC := by
  obtain ⟨t, f, here⟩ := enter h live site
  have cap := price_bound f.ready here
  unfold GroupEntry.program at here
  obtain ⟨v, i, det, result⟩ := GroupGate.Test.one_run f.ready.input one f.path.live
    (Compile.placed_left here) (zeroDraw (d.gate o))
  have arms := Compile.placed_right here
  rw [GroupGate.joint_length] at arms
  obtain ⟨z, suffix, route⟩ := choose f.ready.input.layout result arms
  have main : FlagImage.Local P t v (GroupEntry.pre (d.gate o) P t) :=
    ⟨⟨i, result.bound.trans (Nat.le_add_right ..), det⟩,
      result.time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _), result.live⟩
  have tail := main.join suffix
  have bound := enlarge (f.localRun.join tail) cap
  obtain ⟨j, _, path⟩ := tail.run
  have wf := Verdict.run_wellFormed P j f.well (t := z)
    (by rw [path, PMF.mem_support_pure_iff])
  obtain ⟨k, hk, done⟩ := bound.run
  exact ⟨t, z, k, f, done, arrive h f route wf, hk, bound.time⟩

theorem split_edge : ¬ (empty 0).Dense ∧ ¬ (empty 1).Dense ∧ (empty 2).Dense := by
  simp [strict]

theorem total (v : ℕ) :
    let D := (empty v).gate .forward
    D.total (zeroDraw D) = 1+v+1 := by
  intro D
  have hv : D.v = v := List.length_replicate
  rw [Data.total, hv]
  rfl

/-- At total 512 the first gate accepts. Credit is exactly zero and
the instruction after the return would overwrite the stack anchor. -/
theorem equality (old : ℕ → ℤ) :
    let s := start (empty 510) 11 old
    ∃ z k, run (host .forward 11) k s = PMF.pure z ∧ z.pc = 883 ∧
      z.halted = false ∧ z.mem 135 = 0 ∧ z.mem 102 = 512 ∧ z.mem 104 = 265 ∧
      z.mem 182 = 265 ∧ z.mem 190 = old 190 ∧ Cleared z.mem ∧
      (host .forward 11)[z.pc]? = some (.const 190 0) := by
  intro s
  let D := (empty 510).gate .forward
  have ok : D.Pass (zeroDraw D) := by
    have cap : D.Q = 512 := GroupGate.Test.cap_zero D
    change D.total (zeroDraw D) ≤ D.Q
    rw [cap, total]
  obtain ⟨_, z, k, _, path, r, _, _⟩ := singleton (empty_input (v := 510) (by decide) 11 old)
    rfl rfl (embedded .forward 11)
  obtain ⟨_, pc, init⟩ := r.accepted ok
  have cr : z.mem 135 = 0 := by
    have val := init.bank.credit
    rw [total, GroupGate.Test.cap_zero] at val
    exact val
  have p : z.pc = 883 := pc
  exact ⟨z, k, path, p, r.live, cr, r.input.worker.quota.trans (by decide),
    r.input.worker.base, r.target, r.anchor, r.cleared, by rw [p]; exact after .forward 11⟩

/-- At total 513 the real jump returns to PC 1, clearing the incumbent.
There is no high storage requirement before F, even with 511 other rows. -/
theorem over_by_one (old : ℕ → ℤ) :
    let s := start (empty 511) 11 old
    ∃ z k, run (host .forward 11) k s = PMF.pure z ∧ z.pc = 1 ∧
      z.halted = false ∧ z.mem 183 = 0 ∧ z.mem 184 = 0 ∧ z.mem 185 = 0 ∧
      z.mem 190 = old 190 ∧ z.mem 182 = 265 ∧ Cleared z.mem ∧
      Guest.Clean (z.mem 173).toNat z.mem := by
  intro s
  let D := (empty 511).gate .forward
  have no : ¬ D.Pass (zeroDraw D) := by
    change ¬ D.total (zeroDraw D) ≤ D.Q
    rw [GroupGate.Test.cap_zero, total]
    decide
  obtain ⟨_, z, k, _, path, r, _, _⟩ := singleton (empty_input (v := 511) (by decide) 11 old)
    rfl rfl (embedded .forward 11)
  obtain ⟨_, pc, miss, row, key⟩ := r.rejected no
  exact ⟨z, k, path, pc, r.live, miss, row, key, r.anchor, r.target, r.cleared,
    by rw [r.free, Int.toNat_natCast]; exact r.clean⟩

def pc (o : Side) : ℕ := o.pick 7 23

theorem pass (o : Side) (a : (signed.gate o).Draw) : (signed.gate o).Pass a := by
  let D := signed.gate o
  have k : D.K a ≤ D.u*D.u := FlexBucket.count_bound ..
  have u : D.u ≤ 4 := by cases o <;> decide
  have v : D.v ≤ 4 := by cases o <;> decide
  have q : D.Q = 1024 := by cases o <;> decide
  have kk := k.trans (Nat.mul_le_mul u u)
  change D.u + D.v + D.K a ≤ D.Q
  omega

/-- Every draw, including collisions, reaches the group bank. The two
tables really overlap, and only one of 127 and 128 points to the target.
The independent scoring pointer 182 always points to -3. -/
theorem signed_return (old : ℕ → ℤ) (o : Side) (a : (signed.gate o).Draw) :
    let s := start signed (pc o) (data old)
    let H := host o (pc o)
    ∃ z k, z ∈ (run H k s).support ∧ z.pc = pc o + 872 ∧ z.halted = false ∧
      z.mem 100 = o.pick (2 : ℤ) 4 ∧ z.mem 123 = o.pick (4 : ℤ) 2 ∧
      z.mem 103 = o.pick (265 : ℤ) 266 ∧ z.mem 130 = o.pick (266 : ℤ) 265 ∧
      z.mem 104 = 271 ∧ z.mem 127 = o.pick (266 : ℤ) 270 ∧
      z.mem 128 = o.pick (270 : ℤ) 266 ∧ z.mem 182 = 266 ∧ z.mem 266 = -3 ∧
      z.mem 270 = 0 ∧ z.mem 190 = old 190 ∧ Cleared z.mem ∧
      BucketDraw.read (signed.gate o).u 1 271 z = a ∧
      z.time ≤ s.time + price signed H.length 1 := by
  intro s H
  obtain ⟨_, _, c⟩ := execute (signed_input (pc o) old) rfl (embedded o (pc o))
  obtain ⟨x, _, _, r, physical, _, time⟩ := c.realize a
  have ports := r.input.resident.ports
  have worker := r.input.worker
  refine ⟨x.state, x.ticks, physical, (r.accepted (pass o a)).2.1, r.live,
    worker.count.trans ?_, ports.countY.trans ?_, worker.rows.trans ?_, ports.other.trans ?_,
    worker.base, ports.first.trans ?_, ports.second.trans ?_, r.target, ?_, ?_, r.anchor,
    r.cleared, ?_, time⟩
  all_goals try (cases o <;> rfl)
  · exact r.high 266 (by decide) (.inl (by decide))
  · exact r.zero 0
  · exact (BucketDraw.read_eq r.tape).trans (BucketDraw.decode_encode a)

/-- Arbitrarily wide signed dirt, including old outputs, zero source and
all 39 unused words. Even an incoming peak of zero is allowed. -/
theorem dirty (x : ℤ) (o : Side) :
    let s := start signed (pc o) (data (fun _ => x))
    s.peak = 0 ∧ s.mem 20 = x ∧ s.mem 104 = x ∧ s.mem 182 = x ∧
    (∀ i, Unused i → s.mem i = x) ∧
    ∃ z, run (host o (pc o)) 66 s = PMF.pure z ∧ Cleared z.mem ∧
      z.mem 190 = x ∧ z.mem 182 = 266 ∧ z.mem 104 = 271 ∧
      z.time ≤ s.time + setupPrice signed := by
  intro s
  obtain ⟨z, r, _⟩ := enter (signed_input (pc o) (fun _ => x)) rfl (embedded o (pc o))
  exact ⟨rfl, rfl, rfl, rfl, by
    intro i hi
    rcases hi with ⟨_, _⟩ | rfl | ⟨_, _⟩ <;> first | rfl | interval_cases i <;> rfl,
    z, r.path.run_eq, r.ready.cleared, r.ready.anchor, r.ready.target,
    r.ready.input.worker.base, r.path.paid⟩

/-- Reversal makes the 23-row table the first table. An all-zero offset
produces 529 pairs, so even the ID emission test fails. -/
theorem reverse_overflow (old : ℕ → ℤ) :
    let s := start (empty 23) 23 old
    let D := (empty 23).gate .reverse
    ∃ z k, z ∈ (run (host .reverse 23) k s).support ∧ z.pc = 1 ∧ z.halted = false ∧
      z.mem 100 = 23 ∧ z.mem 123 = 1 ∧ z.mem 252 = 529 ∧ z.mem 254 = 0 ∧
      z.mem 182 = 265 ∧ z.mem 190 = old 190 ∧ Cleared z.mem ∧
      z.mem 183 = 0 ∧ BucketDraw.read 23 0 265 z = zeroDraw D := by
  intro s D
  let a := zeroDraw D
  have size : D.K a = 529 :=
    GroupGate.Test.all_pairs (u := 23) (0 : Spec.Coeff 0) (r := BucketDraw.k D.u) 0
  have overflow : ¬ D.K a ≤ D.Q := by
    rw [size, GroupGate.Test.cap_zero]
    decide
  have bad : ¬ D.Pass a := mt (D.fits a) overflow
  obtain ⟨_, _, c⟩ := execute (empty_input (v := 23) (by decide) 23 old) rfl
    (embedded .reverse 23)
  obtain ⟨x, _, _, r, physical, _, _⟩ := c.realize a
  obtain ⟨miss, pc, flag, _⟩ := r.rejected bad
  obtain ⟨v, k, out, reset⟩ := miss.history
  have count := (reset.frame 252 (by decide)).trans out.output.count
  have emit := (reset.frame 254 (by decide)).trans out.output.emit
  rw [size] at count
  rw [ite_eq_right overflow] at emit
  exact ⟨x.state, x.ticks, physical, pc, r.live, r.input.worker.count, r.input.resident.ports.countY,
    count, emit, r.target, r.anchor, r.cleared, flag,
    (BucketDraw.read_eq r.tape).trans (BucketDraw.decode_encode a)⟩

#print axioms singleton
#print axioms split_edge
#print axioms equality
#print axioms over_by_one
#print axioms signed_return
#print axioms dirty
#print axioms reverse_overflow
end CVPRelease.DenseFeed.Test
