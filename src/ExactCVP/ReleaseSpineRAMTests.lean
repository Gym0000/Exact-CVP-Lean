import ExactCVP.ReleaseSpineRAMGuards

/-! # Widths of all actual branch tests, including the nested search -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {n a d b j k l L F : ℕ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

variable {A' B : ℕ} {x : Text}

theorem call_tests (hn : 0 < n) (high : 257 ≤ a) (legal : Admissible sq s C b f p)
    (x : Input a f.start C p u) (addr : WindowStep.addrBudget a n L ≤ A')
    (wide : WindowStep.wordBudget a n L (entryBits C b) ≤ B) :
    Tests L A' B NextNorm.text u (callFuel sq C f p) := by
  intro P e he live code lim
  have input : Input a f.start C p e.mem := he.symm ▸ x
  obtain ⟨z, _, go⟩ := (legal.paid hn).call a high e input live
  obtain ⟨states, ops, tr, _, cost⟩ := (go P code L lim).2.prices
  intro i hi y hy _ op fetch r t eq
  rw [tr.path i hi.le] at hy
  obtain rfl : y = states i := (PMF.mem_support_pure_iff _ _).mp hy
  have jump := (Option.some.inj ((tr.fetch _ hi).symm.trans fetch)).trans eq
  have price := (cost i hi).1
  rw [jump] at price
  exact ⟨(price.1 t (by simp [pricedAddresses])).trans_le
    (Nat.pow_le_pow_right (by decide) addr), (price.2 _ (by simp [operands])).trans wide⟩

theorem arm_tests (h : Limits L A' B) (reg : 256 < W.hi)
    (flag : u 55 = if f.result.variance.isSome then 0 else 1)
    (arm : Arm W a C f u v) : Tests L A' B advance u (armFuel f) := by
  cases e : f.result.variance with
  | none =>
    rw [e] at flag
    change u 55 = 1 at flag
    have op := Build.const_run (m := u) (E := armWrites) r[219] 0 reg
      (by simp [mem_arm]) (Nat.zero_le _)
    rw [armFuel, e]
    exact Tests.yes (r := r[55]) (y' := NextNorm.reload) h
      (by change 0 < u 55; omega) (by change bits (u 55) ≤ B; rw [flag]; exact h.one)
      (Tests.direct op.steps rfl rfl)
  | some q =>
    have openCut := arm.openCut (by rw [e]; simp)
    obtain ⟨_, tr, _⟩ := openCut.updated
    rw [armFuel, e]
    exact Tests.no (r := r[55]) (x := .atom (.const r[219] 0)) h
      (by change ¬0 < u 55; rw [openCut.flag]; omega)
      (by change bits (u 55) ≤ B; rw [openCut.flag]; exact Nat.zero_le _)
      tr.steps (Tests.direct tr.steps rfl rfl)

structure Control (W : Window) (a n b L A' B : ℕ) : Prop extends Limits L A' B where
  high : 257 ≤ a
  reg : 256 < W.hi
  addr : WindowStep.addrBudget a n L ≤ A'
  wide : WindowStep.wordBudget a n L b ≤ B
  rank : n.size ≤ B

theorem Round.tests (leg : Round W a d j sq s C b f p u v)
    (bounds : Control W a n (entryBits C b) L A' B) :
    Tests L A' B body u (bodyFuel sq C f p) := by
  obtain ⟨x, w, wr, arm⟩ := leg.stages
  have testSize : bits (u 205) ≤ B := by rw [wr.ready.input.rank]; exact bounds.rank
  have choose : Tests L A' B select u (selectFuel sq C f p) := by
    rw [selectFuel]
    split
    · rename_i eq
      have off : ¬0 < u 205 := by simp [wr.ready.input.rank, eq]
      obtain ⟨_, tr, _⟩ := empty_trace bounds.reg u
      exact Tests.no (r := r[205]) (x := NextNorm.text) bounds.toLimits off testSize tr.steps
        (Tests.direct tr.steps rfl rfl)
    · rename_i nz
      have on : 0 < u 205 := by rw [wr.ready.input.rank]; omega
      exact Tests.yes (r := r[205]) (y' := empty) bounds.toLimits on testSize
        (call_tests (Nat.pos_of_ne_zero nz) bounds.high wr.legal wr.ready.input bounds.addr bounds.wide)
  have saveOK : Tests L A' B save x 19 := Tests.direct wr.savePath.steps rfl rfl
  exact choose.seq wr.selected.path.steps
    (saveOK.seq wr.savePath.steps (arm_tests bounds.toLimits bounds.reg wr.flag arm))

theorem Walk.tests (history : Walk W a d sq s C b j p fs u v)
    (bounds : Control W a n (entryBits C b) L A' B) :
    Tests L A' B loop u (loopFuel sq C p fs) := by
  induction history with
  | @last j p f u z leg stop =>
    rw [loopFuel_single]
    have off : (z.update ctl 1) 219 = 0 := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, (leg.terminal stop).2.1]
    exact Tests.more bounds.toLimits leg.start.1.more leg.path.steps (leg.tests bounds)
      (Tests.done bounds.toLimits off)
  | more leg _ _ ih =>
    rw [loopFuel_cons]
    exact Tests.more bounds.toLimits leg.start.1.more leg.path.steps (leg.tests bounds) ih

theorem control (high : 257 ≤ a) (d L : ℕ) (C : Cache n) (p : Fraction) :
    Control (workspace a d C p) a n (width C p) L (address a d n L)
      (wordBound n (inputBits C p) (address a d n L)) := by
  have big : max (workspace a d C p).hi L < 2^address a d n L :=
    Nat.size_le.mp (address_le ..)
  refine ⟨⟨(le_max_right ..).trans_lt big, Nat.succ_pos _⟩, high, room ..,
    Nat.le_add_right .., guard_le .., ?_⟩
  unfold wordBound address WindowStep.addrBudget
  omega

theorem Complete.tests (h : Complete a d sq s C p u v) (high : 257 ≤ a) (L : ℕ) :
    Tests L (address a d n L) (wordBound n (inputBits C p) (address a d n L))
      text u (fuel sq s C p) := by
  have cap := control high d L C p
  have path := (init_trace cap.reg u).1.steps
  exact (Tests.direct path rfl rfl).seq path (h.walk.tests cap)

#print axioms call_tests
#print axioms Round.tests
#print axioms Complete.tests

end CVPRelease.SpineRAM
