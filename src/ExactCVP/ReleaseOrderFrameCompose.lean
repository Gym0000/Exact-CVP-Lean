import ExactCVP.ReleaseOrderFrameStream

/-! # Two supported order calls in the same flat program -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)

/-- The three execution witnesses and the two intervening physical branches.
Order durations need not be equal or deterministic. -/
structure Journey (H : Program) (F f g w v k l : ℕ) (s a b c d t : State)
    {n : ℕ} (x y : Option (Coeff n)) : Prop where
  start : Execution H startOps s.mem (free F) (startWrites F) s a
  first : b ∈ (run H k a).support
  between : Execution H (returnOps .first) s.mem f (returnWrites .first F) b c
  second : d ∈ (run H l c).support
  finish : Execution H (returnOps .second) s.mem g (returnWrites .second F) d t
  storage : History F f g w v s.mem a.mem b.mem c.mem d.mem t.mem x y

variable {H : Program} {s a b c d t : State} {F f g w v k l n : ℕ}
  {x y : Option (Coeff n)}

theorem fee_mono (k w : ℕ) (le : f ≤ g) :
    fee k w (addressBits f) ≤ fee k w (addressBits g) := by
  have bound : addressBits f ≤ addressBits g := Nat.size_le_size le
  rw [fee_eq, fee_eq]
  gcongr

namespace Journey

variable (j : Journey H F f g w v k l s a b c d t x y)
include j

theorem supported : t ∈ (run H (44+k+49+l+49) s).support := by
  rw [run_add]
  refine (PMF.mem_support_bind_iff ..).mpr
    ⟨d, ?_, by rw [show run H 49 d = PMF.pure t from j.finish.run_eq, PMF.mem_support_pure_iff]⟩
  rw [run_add]
  refine (PMF.mem_support_bind_iff ..).mpr ⟨c, ?_, j.second⟩
  rw [run_add, show run H (44+k) s = run H k a from j.start.resume k]
  exact (PMF.mem_support_bind_iff ..).mpr
    ⟨b, j.first, by rw [show run H 49 b = PMF.pure c from j.between.run_eq,
      PMF.mem_support_pure_iff]⟩

theorem pure (one : run H k a = PMF.pure b) (two : run H l c = PMF.pure d) :
    run H (44+k+49+l+49) s = PMF.pure t := by
  rw [run_add, run_add H (44+k+49) l, run_add H (44+k) 49,
    show run H (44+k) s = run H k a from j.start.resume k, one, PMF.pure_bind,
    show run H 49 b = PMF.pure c from j.between.run_eq, PMF.pure_bind,
    two, PMF.pure_bind]
  exact j.finish.run_eq

theorem clock :
    t.time = s.time + Clear.blockCharge startOps s.mem + (b.time-a.time) +
      Clear.blockCharge (returnOps .first) b.mem + (d.time-c.time) +
      Clear.blockCharge (returnOps .second) d.mem := by
  have first := FasterSVP.RAM.run_time_mono H k a b j.first
  have second := FasterSVP.RAM.run_time_mono H l c d j.second
  rw [← j.start.clock, Nat.add_sub_of_le first, ← j.between.clock, Nat.add_sub_of_le second,
    j.finish.clock]

/-- All frame overhead is bounded by one polynomial at the last frontier.
The two intervening charges are the actual elapsed clocks. -/
theorem paid :
    t.time ≤ s.time + (b.time-a.time) + (d.time-c.time) +
      fee 142 (savedBits s.mem) (addressBits g) := by
  have b₁ : Clear.blockCharge startOps s.mem ≤ fee 44 (savedBits s.mem) (addressBits g) :=
    j.start.bill_le.trans (fee_mono _ _ (j.storage.first.growth.trans j.storage.second.growth))
  have b₂ : Clear.blockCharge (returnOps .first) b.mem ≤
      fee 49 (savedBits s.mem) (addressBits g) :=
    j.between.bill_le.trans (fee_mono _ _ j.storage.second.growth)
  have b₃ : Clear.blockCharge (returnOps .second) d.mem ≤
      fee 49 (savedBits s.mem) (addressBits g) := j.finish.bill_le
  rw [j.clock]
  unfold fee at *
  omega

theorem deliver (ok : Compatible F b.mem d.mem x y) :
    Delivered F g (max w v) s.mem b.mem d.mem t.mem x y := j.storage.deliver ok

end Journey

/-- Run the frame online. The second call can depend on the entire first
return. The caller may select any supported branch and any live return
placement each time. Compatibility is needed only to consume the stream. -/
theorem compose (entry : Entry F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc startCode) :
    ∃ a, Execution H startOps s.mem (free F) (startWrites F) s a ∧
      Ready F (free F) s.mem a.mem ∧
    ∀ {k f w n : ℕ} {b : State} {x : Option (Coeff n)},
      b ∈ (run H k a).support → Completed (free F) f w a.mem b.mem x →
      b.halted = false → Guest.Placed H b.pc betweenCode →
    ∃ c, Execution H (returnOps .first) s.mem f (returnWrites .first F) b c ∧
      Published .first F f s.mem b.mem c.mem ∧ Ready F f s.mem c.mem ∧
    ∀ {l g v : ℕ} {d : State} {y : Option (Coeff n)},
      d ∈ (run H l c).support → Completed f g v c.mem d.mem y →
      d.halted = false → Guest.Placed H d.pc finishCode →
    ∃ t, Journey H F f g w v k l s a b c d t x y ∧
      t ∈ (run H (44+k+49+l+49) s).support ∧
      t.time ≤ s.time + (b.time-a.time) + (d.time-c.time) +
        fee 142 (savedBits s.mem) (addressBits g) ∧
      (Compatible F b.mem d.mem x y → Delivered F g (max w v) s.mem b.mem d.mem t.mem x y) := by
  obtain ⟨a, start, ready, _⟩ := start_placed entry live site
  refine ⟨a, start, ready, ?_⟩
  intro k f w n b x first one live₁ site₁
  obtain ⟨c, between, post, next⟩ := between_placed ready one live₁ site₁
  refine ⟨c, between, post, next, ?_⟩
  intro l g v d y second two live₂ site₂
  obtain ⟨t, finish, out, _⟩ := finish_placed next two live₂ site₂
  have j : Journey H F f g w v k l s a b c d t x y :=
    ⟨start, first, between, second, finish, ready, one, post, two, out⟩
  exact ⟨t, j, j.supported, j.paid, j.deliver⟩

#print axioms fee_mono
#print axioms Journey.supported
#print axioms Journey.pure
#print axioms Journey.clock
#print axioms Journey.paid
#print axioms Journey.deliver
#print axioms compose

end CVPRelease.OrderFrame
