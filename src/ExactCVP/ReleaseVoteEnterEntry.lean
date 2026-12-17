import ExactCVP.ReleaseVoteEnterPlaced

/-!
# Linking the entry to the amplified call

The vote allowance can be fixed before the search. Monotonicity here
includes the guest's installation journal and its subsequent cleanup.
No solver law is needed to reach the vote.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Adaptive (Charge)

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}
variable {hN : 0 < N} {Z : Program} {T : ℕ → ℕ} {s t : State} {pc lim : ℕ}

/-- Place the existing repeated guest immediately at the return address. -/
def linked (pc : ℕ) (Z : Program) : Program := code pc ++ Repeat.code (pc+119) Z

theorem linked_length (pc : ℕ) (Z : Program) : (linked pc Z).length = 175 + 16*Z.length := by
  rw [linked, List.length_append, code_length, Repeat.size, BoolCall.size]
  omega

theorem linked_placed (before Z after : Program) :
    Guest.Placed (before ++ linked before.length Z ++ after) before.length
      (linked before.length Z) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem parts {H : Program} (pl : Guest.Placed H pc (linked pc Z)) :
    Guest.Placed H pc (code pc) ∧ Guest.Placed H (pc+119) (Repeat.code (pc+119) Z) := by
  unfold linked at pl
  have next := Compile.placed_right pl
  rw [code_length] at next
  exact ⟨Compile.placed_left pl, next⟩

private theorem journal_mono (F : ℕ) {i j : ℕ} (le : i ≤ j) :
    Guest.logBits F (List.range i) ≤ Guest.logBits F (List.range j) := by
  induction le with
  | refl => exact le_rfl
  | step _ ih =>
    rw [List.range_succ, Heap.logBits_snoc]
    exact ih.trans (Nat.le_add_right ..)

private theorem call_time_mono (F pc n T : ℕ) {i j : ℕ} (le : i ≤ j) :
    BoolCall.time F pc n i T ≤ BoolCall.time F pc n j T := by
  have more : i+1 ≤ j+1 := Nat.succ_le_succ le
  have log := journal_mono F more
  have extent := Nat.add_le_add_right more (T+1)
  have install := Nat.mul_le_mul_right (1+addressBits F+addressBits pc)
    (Nat.mul_le_mul_left 308 more)
  have price := Nat.mul_le_mul_left (T+1) (Simulation.price_mono F (pc+15) n extent)
  have clear := Verdict.overhead_mono F (Simulation.boundary (pc+15) n) extent
  simp only [BoolCall.time, Verdict.allowance, Invoke.allowance, List.length_range]
  omega

theorem repeat_mono (F p pc n T L : ℕ) {i j : ℕ} (le : i ≤ j) :
    Repeat.steps i T L ≤ Repeat.steps j T L ∧
    Repeat.time F p pc n i T L ≤ Repeat.time F p pc n j T L := by
  have fuel : BoolCall.steps i T ≤ BoolCall.steps j T := by
    simp only [BoolCall.steps, Install.ticks, Verdict.fuel, Verdict.steps_eq]
    omega
  have price := call_time_mono F (Repeat.callPC pc) n T le
  exact ⟨Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left L (Nat.add_le_add_right fuel 4)) 6) 5,
    Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left L (Nat.add_le_add_right price _)) _) _⟩

/-- Query-independent charge at the vote PC. Capacity includes the header. -/
def guestCharge (Z : Program) (T : ℕ → ℕ) (k F p pc P : ℕ) : Charge :=
  ⟨Repeat.steps (capacity P - 1) (T P) (Vote.repetitions k),
    Repeat.time F p pc Z.length (capacity P - 1) (T P) (Vote.repetitions k)⟩

theorem call_fits (legal : Walk.Valid q) (Z : Program) (T : ℕ → ℕ) (k F p pc : ℕ) :
    (Adaptive.callCharge Z T k F p pc q).fits (guestCharge Z T k F p pc P) := by
  have := wire_fits legal
  exact repeat_mono F p pc Z.length (T P) (Vote.repetitions k) (by omega)

/-- A complete entry in a caller with possibly larger write and charge
allowances. No continuation, jump after the vote or solver hypothesis. -/
theorem entry {α : Type} {M : Adaptive.Host P α}
    (b : Pending hN x P base dst h r c p F k s.mem)
    (hi : p + capacity P ≤ W.hi) (hw : width h P ≤ W.width)
    (live : s.halted = false) (wf : WellFormed s)
    (pl : Guest.Placed M.program s.pc (linked s.pc Z)) (limit : s.pc+119 ≤ lim)
    (sub : allowance dst p P ⊆ M.writes)
    (fuel : (charge W lim P).fits M.budget.enter)
    (guest : (guestCharge Z T k F p (s.pc+119) P).fits M.budget.guest) :
    ∃ t d, Adaptive.Entry M Z T k (c.query hN x P h r) s t F p d ∧
      Return W lim M.program s t d hN x P base dst h r c p F k := by
  obtain ⟨start, next⟩ := parts pl
  obtain ⟨t, d, ret⟩ := placed b hi hw live wf start limit
  have bound := call_fits b.legal Z T k F p (s.pc+119)
  refine ⟨t, d, ⟨ret.enlarge sub fuel, ?_, ret.start, ?_⟩, ret⟩
  · rw [ret.pc]
    exact next
  · rw [ret.pc]
    exact ⟨bound.1.trans guest.1, bound.2.trans guest.2⟩

/-- A physical vote return preserves the encoder destination as well as
the search descriptors and the three read-only tables. -/
theorem Complete.after {y : Flow.Exit Bool} {τ : ℕ}
    (done : Complete hN x P base dst h r c p F k m t.mem)
    (low : 258 ≤ base)
    (back : Repeat.End Z F p (Vote.repetitions k) τ t (Signed.wire (c.query hN x P h r)) y) :
    Resident x P base dst h r c p F (Vote.repetitions k) y.state.mem := by
  have reg : y.state.mem 204 = t.mem 204 := back.same _ (by rw [Repeat.mem_scratch]; omega)
  have cell (a : ℕ) (ha : base ≤ a) (i j : Fin N) :
      y.state.mem (a+i.val*N+j.val) = t.mem (a+i.val*N+j.val) :=
    back.same _ (by rw [Repeat.mem_scratch]; omega)
  refine ⟨?_, done.fixed.frame back.same, done.cursor.frame back.same, reg.trans done.dest,
    back.rounds, back.ptr, back.bank, back.clean⟩
  exact ⟨fun i j => (cell base le_rfl i j).trans (done.encoded.1 i j),
    fun i j => (cell (base+N*N) (by omega) i j).trans (done.encoded.2.1 i j),
    fun i j => (cell (base+N*N+N*N) (by omega) i j).trans (done.encoded.2.2 i j)⟩

/-- The entry portion of the flat site's call obligation, in terms of the
request actually read from the caller. The level and all varying fields
are supplied by the existing walk representation. -/
theorem site_entry {S : WalkState.Site}
    (hN : 0 < N) (node : WalkState.Here S x P h r c s) (ask : c.phase = .ask)
    (hp : 2 ≤ P) (fit : N ≤ P) (hx : Fits x h)
    (layout : Layout N P S.base S.dst p F)
    (dest : s.mem 204 = (p : ℤ)) (rounds : s.mem 218 = (Vote.repetitions k : ℤ))
    (ptr : s.mem 219 = (p : ℤ)) (bank : s.mem 220 = (F : ℤ)) (clean : Guest.Clean F s.mem)
    (pl : Guest.Placed S.program s.pc (linked s.pc Z))
    (sub : allowance S.dst p P ⊆ S.writes)
    (fuel : (charge (window h P p) (s.pc+119) P).fits S.budget.enter)
    (guest : (guestCharge Z T k F p (s.pc+119) P).fits S.budget.guest) :
    let q := WalkState.requested hN P s.mem
    ∃ t d, Adaptive.Entry (S.host hN x P h) Z T k q s t F p d ∧
      t.pc = s.pc + 119 ∧ Complete hN x P S.base S.dst h r c p F k s.mem t.mem ∧
      ∀ y, Repeat.End Z F p (Vote.repetitions k) (T P) t (Signed.wire q) y →
        Resident x P S.base S.dst h r c p F (Vote.repetitions k) y.state.mem := by
  have b : Pending hN x P S.base S.dst h r c p F k s.mem :=
    ⟨⟨node.encoded, node.params, node.cursor, dest, rounds, ptr, bank, clean⟩,
      layout, hp, fit, hx, node.bound, node.valid, ask, WalkState.State.query_valid node.valid hN x hp r⟩
  obtain ⟨t, d, e, ret⟩ := entry (M := S.host hN x P h) (W := window h P p)
    b le_rfl le_rfl node.live node.well pl le_rfl sub fuel guest
  dsimp only
  rw [b.read]
  exact ⟨t, d, e, ret.pc, ret.done, fun _ back => ret.done.after layout.low back⟩

end CVPRelease.VoteEnter
