import ExactCVP.ReleaseDockOps

/-! # The exact 18-instruction return and the two cycle entry predicates -/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {base N h w src : ℕ} {u v : Memory} {A B C : HighBits.Edge N}

theorem setup_ok (b : Room W base N h) (a : Scalars base N h u) :
    Pilot.B.DrawBlock W ops u setupWrites (Pointers base N h) := by
  unfold ops
  apply append_block (table_ok b a) (by decide)
  rintro x fx ⟨three, dest⟩
  have side := (fx 211 (by decide)).trans a.side
  apply append_block (field_ok b side three dest) (by decide)
  rintro y fy ⟨one, count, head, tape⟩
  have len := (fy 249 (by decide)).trans ((fx 249 (by decide)).trans a.length)
  apply append_block (payload_ok b len count) (by decide)
  intro z fz amt
  have header := (fz 204 (by decide)).trans head
  have last := bank_ok b ((fz 249 (by decide)).trans len)
    ((fz 20 (by decide)).trans one) amt header
  apply append_block (c := []) last (by decide)
  intro t ft guest
  have fr := fz.trans (frame_mono ft (by decide))
  exact ⟨trivial, trivial, ⟨(fr 213 (by decide)).trans ((fy 213 (by decide)).trans dest),
    (ft 204 (by decide)).trans header, (fr 200 (by decide)).trans tape, guest⟩⟩

/-- One return memory witnesses exact execution, all fetched operands,
the prefix write set and the four descriptor values. -/
theorem setup_exact (b : Room W base N h) (a : Scalars base N h u) :
    ∃ v, Edge.ExactRun W setup u v 18 setupWrites ∧ ShiftBlock.ReadsIn W setup u 18 ∧
      Pointers base N h v := by
  have check := setup_ok b a
  exact ⟨_, Edge.ExactRun.ofBlock ops check.safe check.writes,
    ShiftBlock.ReadsIn.ops ops check.safe, check.result⟩

theorem setup_runs (b : Room W base N h) (a : Scalars base N h u) :
    Runs W setup u 18 setupWrites (Pointers base N h) :=
  (setup_ok b a).runs

theorem scalars (out : ShiftBlock.Result src base w A B C u) :
    Scalars base N (height (encode A B C)) u :=
  ⟨out.regs.dim, out.outputs.side, out.regs.basePtr, out.outputs.mult⟩

/-- All values from normalization survive, including the saved maximum,
the denominator, the multiplier length and the repetition count. -/
theorem keep_shift (hs : 258 ≤ src) (low : 258 ≤ base)
    (out : ShiftBlock.Result src base w A B C u) (fr : SameOutside setupWrites u v) :
    ShiftBlock.Result src base w A B C v := by
  have keep (a : ℕ) (ha : 258 ≤ a) (i) (hi : i ∈ rg a (3*(N*N))) : v i = u i := by
    have := (mem_rg.mp hi).1
    exact fr i (by rw [mem_setupWrites]; omega)
  exact ⟨⟨(fr 210 (by decide)).trans out.regs.dim,
    (fr 254 (by decide)).trans out.regs.srcPtr, (fr 212 (by decide)).trans out.regs.basePtr⟩,
    ShiftBlock.signed_frame out.source (keep src hs),
    ShiftBlock.signed_frame out.encoded (keep base low),
    (fr 35 (by decide)).trans out.peak,
    ⟨(fr 240 (by decide)).trans out.outputs.height, (fr 211 (by decide)).trans out.outputs.side,
     (fr 214 (by decide)).trans out.outputs.denom, (fr 249 (by decide)).trans out.outputs.mult,
     (fr 218 (by decide)).trans out.outputs.reps⟩, out.heightBound⟩

/-- Physical descriptors and all resident data needed by the probabilistic continuation. -/
structure Ready (src base w : ℕ) (A B C : HighBits.Edge N) (u : Memory) : Prop where
  shifted : ShiftBlock.Result src base w A B C u
  pointers : Pointers base N (height (encode A B C)) u
  unused : Guest.Clean (dst base N) u
  input : let x := encode A B C
          let h := height x
          WalkInit.Input u x base (dst base N) (p base N h) (p base N h) (bank base N h)
  layout : let h := height (encode A B C)
           VoteEnter.Layout N (padSize N h) base (dst base N) (p base N h) (bank base N h)

theorem ready (low : 258 ≤ base) (out : ShiftBlock.Result src base w A B C v)
    (ptrs : Pointers base N (height (encode A B C)) v) (unused : Guest.Clean (dst base N) v) :
    Ready src base w A B C v := by
  let h := height (encode A B C)
  have lay := layout low N h
  have clean : Guest.Clean (bank base N h) v :=
    fun i hi => unused i ((dst_le_bank base N h).trans hi)
  exact ⟨out, ptrs, unused,
    ⟨⟨out.regs.dim, out.outputs.height, out.outputs.denom, ptrs.tape, ptrs.header⟩,
      out.outputs.side, out.regs.basePtr, ptrs.fields, ptrs.guest, out.encoded, clean,
      low, lay.p_low, tape_fits base N h, separate base N h⟩, lay⟩

/-- Observable register values at the call boundary, including the preserved
source descriptor and all five outputs used to initialize the walk. -/
theorem Ready.registers (r : Ready src base w A B C u) :
    let h := height (encode A B C)
    u 210 = (N : ℤ) ∧ u 254 = (src : ℤ) ∧ u 212 = (base : ℤ) ∧
    u 240 = (h : ℤ) ∧ u 211 = (padSize N h : ℤ) ∧ u 214 = ((2^(h+3) : ℕ) : ℤ) ∧
    u 249 = (Walk.multiplierBits N h : ℤ) ∧
    u 218 = (Vote.repetitions (Signed.precision h) : ℤ) ∧
    u 213 = (dst base N : ℤ) ∧ u 204 = (p base N h : ℤ) ∧ u 200 = (p base N h : ℤ) ∧
    u 220 = (bank base N h : ℤ) :=
  ⟨r.shifted.regs.dim, r.shifted.regs.srcPtr, r.shifted.regs.basePtr,
   r.shifted.outputs.height, r.shifted.outputs.side, r.shifted.outputs.denom,
   r.shifted.outputs.mult, r.shifted.outputs.reps, r.pointers.fields,
   r.pointers.header, r.pointers.tape, r.pointers.guest⟩

#print axioms setup_ok
#print axioms setup_exact
#print axioms setup_runs
#print axioms keep_shift
#print axioms ready
#print axioms Ready.registers

end CVPRelease.Dock
