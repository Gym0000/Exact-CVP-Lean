import ExactCVP.ReleaseVoteEnterFrame

/-!
# From the resident walk to the physical input of the repeated guest

Use the exact paths of the two closed texts. The output of the first
path is the entry memory of the second, including registers 202–204.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}
variable {hN : 0 < N}

/-- Both representations remain resident when the connector returns. -/
structure Serialized (dst p F : ℕ) (q : Walk.Query P) (u : Memory) : Prop where
  fields : BlockABI.Fields u dst q
  low : 257 ≤ p
  fits : p + 1 + (Signed.wire q).length ≤ F
  header : u p = ((Signed.wire q).length : ℤ)
  tags : Pilot.B.Tagged u (p+1) (Signed.wire q)
  stores : Spec.Stores (OutStream.bufferView p u) (Signed.wire q)
  endPtr : u 201 = ((p+1+(Signed.wire q).length : ℕ) : ℤ)
  stopped : OutStream.Stopped (dst + OutStream.zwtCount P) u

/-- Memory postcondition before attaching the live PC and accounting metadata. -/
structure Complete (hN : 0 < N) (x : Block N) (P base dst h r : ℕ) (c : WalkState.State)
    (p F k : ℕ) (m u : Memory) : Prop
    extends Resident x P base dst h r c p F (Vote.repetitions k) u,
      Serialized dst p F (c.query hN x P h r) u where
  saved : Preserved m u N base
  frame : SameOutside (writes dst p (c.query hN x P h r)) m u
  phase : u 255 = 0
  read : WalkState.requested hN P u = c.query hN x P h r
  slack : ∀ i : ℕ, p + 1 + (Signed.wire (c.query hN x P h r)).length ≤ i → u i = m i

/-- Adding only liveness and consistent machine accounting gives the
entire repeat ABI. The guest will reload its own pointer from 219. -/
theorem Complete.start {s : State} (done : Complete hN x P base dst h r c p F k m s.mem)
    (live : s.halted = false) (well : WellFormed s) :
    Repeat.Start F p (Vote.repetitions k) s (Signed.wire (c.query hN x P h r)) :=
  ⟨live, well, done.bank, done.ptr, done.rounds, done.low, done.fits, done.header,
    done.tags, done.clean⟩

theorem Complete.source (done : Complete hN x P base dst h r c p F k m u) :
    Install.Source p (Signed.wire (c.query hN x P h r)) u := ⟨done.header, done.tags⟩

/-- The generator has already supplied the field pointer, count and
signed words. The only further input is the preserved wire pointer. -/
theorem stream_exact (a : Layout N P base dst p F) (hi : p + capacity P ≤ W.hi)
    (hw : OutStream.zwtWidth P ≤ W.width) (legal : Walk.Valid q)
    (fields : BlockABI.Fields m dst q) (dest : m 204 = (p : ℤ)) :
    ∃ u, ExactRun W OutStream.stream m u (OutStream.cost false (HashBlock.fields q))
        (OutStream.writes p (1+(Signed.wire q).length)) ∧ Serialized dst p F q u := by
  have count := HashBlock.fields_length q
  have layout : OutStream.Layout W false dst p (HashBlock.fields q).length
      (OutStream.zwtWidth P) := by rw [count]; exact a.stream hi
  have input : OutStream.Input m dst p (HashBlock.fields q) :=
    ⟨fields.base, by rw [count]; exact fields.count, dest, fields.data⟩
  have wide := field_widths legal
  obtain ⟨u, path, done⟩ := OutStream.encoder_trace layout input wide hw
  have saved := done.toResult.input_of_layout layout wide input
  have out : BlockABI.Fields u dst q :=
    ⟨saved.base, by rw [← count]; exact saved.count, saved.data⟩
  exact ⟨u, ⟨path.steps, path.frame, path.writes⟩, out, a.p_low.le, a.fits legal,
    done.header, done.tags, done.toResult.stores, done.cursor, count ▸ done.toStopped⟩

theorem Pending.request (b : Pending hN x P base dst h r c p F k m) :
    BlockABI.Request m N P base dst (2^(h+3)) r c.level c.goal (WalkState.rhs P c.index) :=
  b.cursor.request b.valid b.fixed

theorem Pending.read (b : Pending hN x P base dst h r c p F k m) :
    WalkState.requested hN P m = c.query hN x P h r :=
  b.cursor.requested_eq b.valid hN b.fixed b.encoded

/-- Exact trajectory with a tight prefix frame. Both phases use the same
caller window. Its packet pointer is unrestricted. -/
theorem enter_exact (b : Pending hN x P base dst h r c p F k m)
    (hi : p + capacity P ≤ W.hi) (hw : width h P ≤ W.width) :
    let q := c.query hN x P h r
    ∃ u, ExactRun W enter m u (cost q) (writes dst p q) ∧
      Complete hN x P base dst h r c p F k m u := by
  intro q
  have sizes := input_widths b.side b.fit b.data b.multiplier b.valid
  have lay := b.layout.hash hi
  obtain ⟨v, hash, ready⟩ := HashBlock.program_exact hN b.side b.fit (Nat.two_pow_pos _)
    b.encoded b.request lay sizes hw
  have dest : v 204 = (p : ℤ) := (HashBlock.preserved hash.frame lay.dstLow).1.trans b.dest
  obtain ⟨u, stream, out⟩ := stream_exact (q := q) b.layout hi
    ((stream_width h P).trans hw) b.legal ready.fields dest
  have path : ExactRun W enter m u (cost q) (writes dst p q) :=
    (hash.enlarge Finset.subset_union_left).seq (stream.enlarge Finset.subset_union_right)
  have fr := path.frame.mono (writes_allowed b.legal)
  have kept := b.toResident.keep b.layout fr
  refine ⟨u, path, kept, out, preserved b.layout fr, path.frame, ?_,
    kept.cursor.requested_eq b.valid hN kept.fixed kept.encoded, unused b.layout path.frame⟩
  rw [kept.cursor.phase, b.ask]
  rfl

/-- Tight physical prefix and exact cost, including all overwritten scratch. -/
theorem enter_prefix (b : Pending hN x P base dst h r c p F k m) :
    let q := c.query hN x P h r
    PrefixIn enter m (cost q) (writes dst p q) ∧
      PrefixIn enter m (cost q) (allowance dst p P) := by
  obtain ⟨_, path, _⟩ := enter_exact (W := window h P p) b le_rfl le_rfl
  exact ⟨path.writes, prefixIn_mono path.writes (writes_allowed b.legal)⟩

/-- Uniform runs contract for one site, with the precise final frame
retained in the postcondition even when the allowance is larger. -/
theorem enter_runs (b : Pending hN x P base dst h r c p F k m)
    (hi : p + capacity P ≤ W.hi) (hw : width h P ≤ W.width) :
    Runs W enter m (ticks P) (allowance dst p P) (Complete hN x P base dst h r c p F k m) := by
  obtain ⟨u, path, done⟩ := enter_exact b hi hw
  have allowed := path.enlarge (writes_allowed b.legal)
  exact ⟨u, _, allowed.steps, cost_le b.legal, done, allowed.frame, allowed.writes⟩

/-- A site does not need to compute any resource bound from its payload. -/
theorem runs_of_bounds (b : Pending hN x P base dst h r c p F k m) :
    Runs (window h P p) enter m (844 * P^2 * (1+P.log2)) (allowance dst p P)
      (Complete hN x P base dst h r c p F k m) :=
  (enter_runs (W := window h P p) b le_rfl le_rfl).mono (Finset.Subset.refl _)
    (ticks_le b.side) (fun _ _ done => done)

end CVPRelease.VoteEnter
