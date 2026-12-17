import ExactCVP.ReleaseGroupGateLaw

/-! # Joint prefix frames up to each draw's own return -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open BucketDraw (ticks)
open BucketJoint (During)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

variable {start mid finish : D.Draw → State} {duration extra : D.Draw → ℕ}

def afterDraw : Text := .seq BucketJoint.suffix code

theorem afterDraw_size : (lowered afterDraw).size = 720 := rfl

theorem joint_split (pc : ℕ) : jointProgram pc =
    BucketDraw.program pc ++ fragment ctl (lowered afterDraw) (pc+50) := by
  rw [joint_eq]
  change fragment ctl (.seq (lowered BucketDraw.code) (lowered BucketJoint.suffix)) pc ++
    program (pc+323) = _ ++ fragment ctl (.seq (lowered BucketJoint.suffix) (lowered code)) _
  rw [LinftySVP.Algorithm.Structured.fragment_seq,LinftySVP.Algorithm.Structured.fragment_seq,
    BucketDraw.code_size,BucketJoint.suffix_size,List.append_assoc]
  rfl

/-- Common prefix through key production. The subsequent bucket and
group loops have draw-dependent durations. -/
theorem prefixIn {mem : Memory} (h : Input D mem) :
    PrefixIn jointText mem
      (ticks D.u n + ParityRows.clientTicks D.u n (BucketDraw.k D.u))
      (BucketDraw.writes D.u n D.p ∪
        ParityRows.clientWrites (BucketDraw.xp D.u n D.p) (BucketDraw.l D.u n D.p)
          (BucketDraw.r D.u n D.p) D.u n) := by
  intro P s hm live place
  exact BucketJoint.prefixIn h.bucket P s hm live (split place).1

def jointWrites (D : Data m n) (a : D.Draw) :=
  BucketJoint.writes D.p D.Q D.xs a ∪ writes D a

def tailWindow (D : Data m n) (a : D.Draw) (w : ℕ) : Window :=
  let v := BucketJoint.win D.p D.Q D.xs
  let t := D.window a w
  ⟨258,max v.hi t.hi,max v.width t.width,by decide⟩

namespace Chain

variable (c : Chain D P s start mid finish duration extra)
include c

/-- One deterministic suffix starting immediately after the last draw
descriptor store. Both constituent paths are valid under relocation. -/
theorem after_draw (a : D.Draw) :
    ExactRun (tailWindow D a (D.width s.mem)) afterDraw (start a).mem (finish a).mem
      (duration a + extra a) (BucketJoint.tailWrites D.p D.Q D.xs a ∪ writes D a) := by
  have t := (c.worker.tail a).exactRun
  have x := (c.suffix a).path.exactRun
  exact ⟨(BudgetGate.widenSteps (le_max_left ..) (le_max_left ..) t.steps).seq
    (BudgetGate.widenSteps (le_max_right ..) (le_max_right ..) x.steps),
    t.frame.union_trans x.frame,prefixIn_seq t.steps t.writes x.writes⟩

theorem late (a : D.Draw) (h : BucketJoint.total duration a ≤ i)
    (during : During P s (start a) (ticks D.u n) i y) :
    y ∈ (run P (i-BucketJoint.total duration a) (mid a)).support := by
  have eq : i-ticks D.u n = duration a + (i-BucketJoint.total duration a) := by
    unfold BucketJoint.total at *
    omega
  rcases during with ⟨lt,_⟩ | ⟨_,hy⟩
  · unfold BucketJoint.total at h
    omega
  · rwa [eq,LinftySVP.Algorithm.run_add,(c.worker.tail a).ret.result,PMF.pure_bind] at hy

/-- Dynamic write protection with the actual duration. No assertion
is made about instructions of the caller after an earlier exit. -/
theorem writes_on (a : D.Draw) (hi : i < elapsed duration extra a)
    (during : During P s (start a) (ticks D.u n) i y) (live : y.halted = false)
    (cell : ℕ) (hit : BucketDraw.WritesCell P y cell) : cell ∈ jointWrites D a := by
  rcases lt_or_ge i (BucketJoint.total duration a) with early | late
  · exact Finset.mem_union_left _ (c.worker.writes_on a early during live cell hit)
  · obtain ⟨op,fetch,write⟩ := hit
    unfold elapsed at hi
    exact Finset.mem_union_right _ ((c.suffix a).writes _ (by omega) y
      (c.late a late during) live op fetch cell write)

theorem prefix_frame (a : D.Draw) (hi : i ≤ elapsed duration extra a)
    (during : During P s (start a) (ticks D.u n) i y) :
    y.halted = false ∧ SameOutside (jointWrites D a) s.mem y.mem ∧ Resident D y.mem ∧
    (∀ j, 46 ≤ j → j < 200 → y.mem j = s.mem j) ∧
    (∀ j, 256 < j → (j < D.p ∨ j = D.base-1 ∨ D.next a ≤ j) → y.mem j = s.mem j) ∧
    y.time ≤ s.time + D.jointCharge s.mem P.length := by
  rcases le_total i (BucketJoint.total duration a) with early | late
  · obtain ⟨live,f,time,_⟩ := c.worker.prefix_frame a early during
    have res := c.input.resident.keep c.input.layout
      (fun j lo hj => f.saved j (by omega) (by omega)) (fun j hj lt => f.high j hj (.inl lt))
    refine ⟨live,f.outside.mono Finset.subset_union_left,res,f.saved,?_,?_⟩
    · intro j hj sep
      exact f.high j hj (sep.imp_right (Or.imp_right ((after_ids D a).trans ·)))
    · have size : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
      exact time.trans (Nat.add_le_add_left ((BucketJoint.cost_mono size).trans
        ((Nat.le_add_right ..).trans (D.charge_bound ..))) _)
  · have hy := c.late a late during
    have le : i-BucketJoint.total duration a ≤ extra a := by unfold elapsed at hi; omega
    have ex := c.suffix a
    have f := frame c.input (c.worker.paid a) (ex.kept _ le y hy)
    obtain ⟨v,hv⟩ := (run P (extra a - (i-BucketJoint.total duration a)) y).support_nonempty
    have eq : v = finish a := by
      have hv' : v ∈ (run P (extra a) (mid a)).support := by
        rw [← Nat.add_sub_of_le le,LinftySVP.Algorithm.run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨y,hy,hv⟩
      rw [ex.result] at hv'
      exact (PMF.mem_support_pure_iff ..).mp hv'
    subst v
    refine ⟨?_,f.outside,f.resident,f.saved,f.high,
      (FasterSVP.RAM.run_mono _ _ _ _ hv).1.trans (c.result a).time⟩
    by_contra bad
    rw [LinftySVP.Algorithm.run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at hv
    exact bad (((PMF.mem_support_pure_iff ..).mp hv) ▸ ex.live)

end Chain

#print axioms afterDraw
#print axioms afterDraw_size
#print axioms joint_split
#print axioms Chain.late
#print axioms prefixIn
#print axioms Chain.after_draw
#print axioms Chain.writes_on
#print axioms Chain.prefix_frame

end CVPRelease.GroupGate
