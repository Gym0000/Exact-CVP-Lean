import ExactCVP.ReleaseWalkAdvancePlaced

/-!
# Handoff at the real majority return

The majority loop's conclusion supplies the bit. The signed walk
representation identifies the residual plan selected by that register.
-/

namespace CVPRelease.WalkAdvance

open WalkState Guest CVPRelease.Flow
open LinftySVP.Algorithm (Program)
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {N P h r base dst : ℕ} {s t : State} {H : Program} {z u : Machine}
  {hN : 0 < N} {x : Block N} {q : Walk.Query P} {f : Bool → Plan N P}

theorem Return.fixed (out : Return H h P z u t) (params : Fixed z.mem N P base dst h r) :
    Fixed u.mem N P base dst h r := by
  have keep (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 215) : u.mem i = z.mem i :=
    out.same i (by rw [mem_writes]; omega)
  exact ⟨(keep _ (by decide) (by decide)).trans params.dim,
    (keep _ (by decide) (by decide)).trans params.side,
    (keep _ (by decide) (by decide)).trans params.source,
    (keep _ (by decide) (by decide)).trans params.fields,
    (keep _ (by decide) (by decide)).trans params.denom,
    (keep _ (by decide) (by decide)).trans params.multiplier⟩

/-- If the resident tables are above the registers, they survive
unchanged, even when tightly packed against the register bank. -/
theorem Return.encoded (out : Return H h P z u t) (hi : 256 ≤ base)
    (enc : BlockABI.Encoded z.mem base x) : BlockABI.Encoded u.mem base x := by
  have keep (i : ℕ) (lo : base ≤ i) : u.mem i = z.mem i :=
    out.same i (by rw [mem_writes]; omega)
  exact ⟨fun i j => (keep _ (by omega)).trans (enc.1 i j),
    fun i j => (keep _ (by omega)).trans (enc.2.1 i j),
    fun i j => (keep _ (by omega)).trans (enc.2.2 i j)⟩

/-- Use the new goal, divisor and signed test directly in the block
request, including the exact contents of the three encoded tables. -/
theorem Return.request (out : Return H h P z u t) (v : t.Valid h) (hN : 0 < N)
    (params : Fixed z.mem N P base dst h r) (hi : 256 ≤ base)
    (enc : BlockABI.Encoded z.mem base x) :
    requested hN P u.mem = t.query hN x P h r :=
  out.cursor.requested_eq v hN (out.fixed params) (out.encoded hi enc)

/-- Place the advance code immediately after the vote. The witness is
the physical successor, whichever answer the repeated call supplied.
There is no soundness or probability hypothesis on the guest. -/
theorem after_vote {Z : Program} {F p L T : ℕ} {y : Exit Bool}
    (hp : 2 ≤ P) (rep : Rep hN x h r s (.call q f))
    (params : Fixed z.mem N P base dst h r) (cursor : s.At h P z.mem)
    (pl : Placed H z.pc (Repeat.code z.pc Z ++ code))
    (back : Repeat.End Z F p L T z (Signed.wire q) y) :
    ∃ u, Return H h P y.state u (dispatch y.state.mem) ∧
      u.pc = z.pc + (Repeat.code z.pc Z ++ code).length ∧
      Fixed u.mem N P base dst h r ∧ u.mem 229 = Verdict.word y.value ∧
      Rep hN x h r (State.read u.mem) (f (Verdict.registerBit y)) := by
  have site : Placed H y.state.pc code := by
    rw [back.next]
    exact Compile.placed_right pl
  obtain ⟨par, a, _, next⟩ := rep.returned params cursor back
  obtain ⟨u, out⟩ := placed hp par.side a rep.valid rep.call.1 back.bit back.live site
  rw [← a.dispatch back.bit] at out
  refine ⟨u, out, ?_, out.fixed par,
    (out.same 229 (by rw [mem_writes]; omega)).trans back.bit, ?_⟩
  · rw [out.next, back.next, List.length_append, code_length, text_size, Nat.add_assoc]
  · rw [out.cursor.read]
    exact next

#print axioms Return.fixed
#print axioms Return.encoded
#print axioms Return.request
#print axioms after_vote

end CVPRelease.WalkAdvance
