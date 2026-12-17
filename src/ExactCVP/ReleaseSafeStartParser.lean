import ExactCVP.ReleaseInput

/-!
# Exact parser clock for complete integer streams

Each d-digit field has length 2d+2 and takes 19d+26 instructions.
The field loop therefore costs 19 times half the wire length plus seven
per field. Initialization takes three instructions and clean exit takes
seven. The path uses the original stream decoder at its actual placement.
-/

namespace CVPRelease.SafeStart

open CVPMachine.Algorithm (Program Memory bits)
open CVPBase.Encoding (Signed pack pack_nil pack_cons)
open CVPBase.RAM (Path)
open CVPBase.IntegerStream (Placed Stable Slice rate width)

/-- Executed steps of the clean parser after raw tape relocation. -/
def parseTicks (L N : ℕ) := 3 + (19 * (L/2) + 7*N + 7)

/-- Executed steps of the full raw loader, including all unrolled spills. -/
def loaderTicks (L N : ℕ) := CVPBase.RAM.Relocate.steps L + parseTicks L N

variable {H : Program} {e w p stop dst : ℕ} {u : Memory}

private theorem open_stream {L : ℕ} (h : Placed H e (p+L) w) (ptr : u 1 = ↑p)
    (len : u 0 = ↑L) :
    ∃ v, Path H 12 (rate w) e u (e+3) v 3 ∧ Stable (p+L) 30 v ∧ v 1 = ↑p := by
  let a₁ := u.update 6 (u 1 + u 0)
  let a₂ := a₁.update 7 30
  have one : Path H 12 (rate w) e u (e+1) a₁ 1 := by
    refine .one (h.fetch 0 (.add 6 1 0) rfl) rfl rfl ?_
    change 5 + bits (u 1) + bits (u 0) ≤ _
    rw [ptr, len]
    change 5 + p.size + L.size ≤ rate w
    have := h.size (Nat.le_add_right p L)
    have := h.size (Nat.le_add_left L p)
    unfold rate
    omega
  have two : Path H 12 (rate w) (e+1) a₁ (e+2) a₂ 1 := by
    refine .one (h.fetch 1 (.const 7 30) rfl) rfl rfl ?_
    change 9 ≤ rate w
    unfold rate
    omega
  have three : Path H 12 (rate w) (e+2) a₂ (e+3) (a₂.update 8 1) 1 := by
    refine .one (h.fetch 2 (.const 8 1) rfl) rfl rfl ?_
    change 6 ≤ rate w
    unfold rate
    omega
  refine ⟨_, (one.seq two).seq three, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [a₂, a₁, Finsupp.update_apply, ptr, len]

private theorem close_stream (h : Placed H e stop w) (st : Stable stop dst u)
    (ptr : u 1 = ↑stop) (within : dst ≤ stop) :
    ∃ v, Path H 12 (rate w) (e+3) u (e+46) v 7 ∧ Stable stop dst v := by
  obtain ⟨a₁, test, state, _⟩ := CVPBase.IntegerStream.test h st ptr le_rfl
  rw [ite_eq_right (Nat.lt_irrefl _)] at test
  let a₂ := a₁.update 9 1
  let a₃ := a₂.update 10 30
  have flag : Path H 12 (rate w) (e+41) a₁ (e+42) a₂ 1 := by
    refine .one (h.fetch 41 (.const 9 1) rfl) rfl rfl ?_
    change 6 ≤ rate w
    unfold rate
    omega
  have base : Path H 12 (rate w) (e+44) a₂ (e+45) a₃ 1 := by
    refine .one (h.fetch 44 (.const 10 30) rfl) rfl rfl ?_
    change 10 ≤ rate w
    unfold rate
    omega
  have count : Path H 12 (rate w) (e+45) a₃ (e+46) (a₃.update 11 (a₃ 7 - a₃ 10)) 1 := by
    refine .one (h.fetch 45 (.sub 11 7 10) rfl) rfl rfl ?_
    change 12 + bits (a₃ 7) + bits (a₃ 10) ≤ _
    rw [show a₃ 7 = ↑dst by simp [a₃, a₂, Finsupp.update_apply, state.out],
        show a₃ 10 = 30 by simp [a₃]]
    change 12 + dst.size + 5 ≤ rate w
    have := h.size within
    unfold rate
    omega
  have enter := test.seq (h.jump 5 41 rfl (by decide) state.one)
  have skip := h.jump 42 44 rfl (by decide) (show a₂ 8 = 1 by
    simp [a₂, Finsupp.update_apply, state.one])
  refine ⟨_, ((enter.seq flag).seq skip).seq (base.seq count), ?_⟩
  exact ((state.update 9 1 (by decide)).update 10 30 (by decide)).update 11 _ (by decide)

private theorem field_clock {fs : List Signed} (h : Placed H e stop w)
    (st : Stable stop dst u) (ptr : u 1 = ↑p) (lo : 30 ≤ dst) (gap : dst+fs.length ≤ p)
    (endPos : p + (pack fs).length = stop) (input : Slice u p (pack fs))
    (small : ∀ f ∈ fs, f.digits.length ≤ w) :
    ∃ v, Path H (dst+fs.length) (rate w) (e+3) u (e+46) v
      (19*((pack fs).length/2) + 7*fs.length + 7) ∧ Stable stop (dst+fs.length) v := by
  induction fs generalizing u p dst with
  | nil =>
    rw [pack_nil, List.length_nil, Nat.add_zero] at endPos
    subst p
    obtain ⟨v, path, done⟩ := close_stream h st ptr (by simpa using gap)
    exact ⟨v, path.widen (by simp; omega), done⟩
  | cons f fs ih =>
    rw [pack_cons, List.length_append] at endPos
    rw [List.length_cons] at gap
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp small
    rw [pack_cons] at input
    obtain ⟨r, first, next, cursor, _, _⟩ :=
      CVPBase.IntegerStream.step h st ptr (by omega) (by omega) (by omega) head input
    obtain ⟨v, more, done⟩ := ih next cursor (by omega) (by omega) (by omega)
      (input.keep first (by omega)).drop tail
    rw [List.length_cons, show dst + (fs.length+1) = dst+1+fs.length by omega,
      pack_cons, List.length_append, Signed.wire_length]
    rw [show 19*((2*f.digits.length + 2 + (pack fs).length)/2) + 7*(fs.length+1) + 7 =
      19*f.digits.length + 26 + (19*((pack fs).length/2) + 7*fs.length + 7) by omega]
    exact ⟨v, (first.widen (Nat.le_add_right ..)).seq more, done⟩

theorem parse_exact (fs : List Signed)
    (here : CVPMachine.Algorithm.Structured.At H e (CVPBase.IntegerStream.code e))
    (ptr : u 1 = ↑p) (len : u 0 = ↑(pack fs).length)
    (src : Slice u p (pack fs)) (gap : 30+fs.length ≤ p) :
    ∃ v, Path H (30+fs.length) (rate (width e (p+(pack fs).length) (pack fs).length))
      e u (e+46) v (parseTicks (pack fs).length fs.length) ∧
        Stable (p+(pack fs).length) (30+fs.length) v := by
  let w := width e (p+(pack fs).length) (pack fs).length
  have h : Placed H e (p+(pack fs).length) w :=
    ⟨here, by unfold w width; omega, by unfold w width; omega⟩
  obtain ⟨r, path, stable, cursor⟩ := open_stream h ptr len
  obtain ⟨v, rest, done⟩ := field_clock h stable cursor le_rfl gap rfl (src.keep path (by omega))
    (fun f hf => (Input.digits_le_pack fs f hf).trans (Nat.le_add_left ..))
  exact ⟨v, (path.widen (by omega)).seq rest, done⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.parseTicks
#print axioms CVPRelease.SafeStart.loaderTicks
#print axioms CVPRelease.SafeStart.parse_exact
