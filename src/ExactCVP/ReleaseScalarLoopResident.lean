import ExactCVP.ReleaseScalarLoopRegisters
import ExactCVP.ReleaseScalarLoopSlots

/-! # Common window and invariants of the resident reader -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open ExpLoop (Exact)

/-- All fields are parameters or caller bounds. No memory contents are
assumed here. The upper endpoint is exclusive. -/
structure Bounds (W : Window) (q c : ℚ) (w p src : ℕ) : Prop where
  positive : 0 < q
  precision : 1 ≤ p
  qbits : ratBits q ≤ w
  cbits : ratBits c ≤ w
  high : 257 < src
  end_le : src + tapeSize q c p ≤ W.hi
  wide : width (w+p) ≤ W.width

variable {W : Window} {m n : Memory} {q c : ℚ} {w p src d l : ℕ}
  {x : Scalar.Tape (tapeSize q c p)} {a : Option ℤ}

theorem Bounds.room (b : Bounds W q c w p src) : 256 < W.hi := by
  have := b.high
  have := b.end_le
  omega

theorem Bounds.fit (b : Bounds W q c w p src) : width (w+p) ≤ (W.env 0).width :=
  b.wide.trans (by simp [Window.env]; omega)

theorem Bounds.small (b : Bounds W q c w p src) : Setup.wordBound w p ≤ (W.env 0).width :=
  (setup_le _ _).trans b.fit

theorem Bounds.tape (b : Bounds W q c w p src) :
    Roll.TapeBounds W src (indexSize q c p) (h p) (attempts p) := by
  have hi := Setup.index_le b.positive b.qbits b.precision c
  have hu := Setup.coin_le b.precision
  refine ⟨b.high, b.end_le, le_trans ?_ b.small⟩
  unfold Setup.wordBound
  omega

theorem Bounds.counter (b : Bounds W q c w p src) (hd : d ≤ attempts p) :
    bits (d : ℤ) ≤ (W.env 0).width := by
  rw [Setup.bits_nat]
  apply (Nat.size_le_size hd).trans
  apply (ScalarBounds.attempts_size b.precision).trans
  apply le_trans _ b.small
  unfold Setup.wordBound
  omega

theorem Bounds.value (b : Bounds W q c w p src) {k : ℤ} (i : Fin (attempts p))
    (ok : slot x i = some k) : bits k ≤ (W.env 0).width := by
  obtain ⟨valid, val, _⟩ := Roll.test_some_iff.mp ok
  have s := ScalarBounds.shifted_bounds b.positive b.qbits b.cbits b.precision
  have hs := (Attempt.candidate_bounds b.positive s valid).signed
  rw [ScalarBounds.signedBits_eq, Attempt.candidate] at hs
  rw [val]
  change (lo q c p + ((pair x i).1.val : ℤ)).natAbs.size ≤ _
  apply le_trans _ b.small
  unfold Setup.wordBound
  omega

/-- State at a guard, or just before the compiler's control write. -/
structure Position (src : ℕ) (x : Scalar.Tape (tapeSize q c p))
    (d l : ℕ) (a : Option ℤ) (m : Memory) : Prop where
  resident : Roll.Resident m q c p src (n := attempts p) x d
  regs : Registers c d l a m

/-- Once the reader has moved the cursor, no further code in the round
disturbs it, the header or the tags. -/
theorem resident_frame (high : 257 < src)
    (r : Roll.Resident m q c p src (n := attempts p) x d)
    (fr : SameOutside (Attempt.writes ∪ auxWrites) m n) :
    Roll.Resident n q c p src (n := attempts p) x d := by
  have keep (i : ℕ) (hi : (220 ≤ i ∧ i ≤ 236) ∨ 257 ≤ i) : n i = m i :=
    fr i (by rw [Finset.mem_union, Attempt.mem_writes, mem_aux]; omega)
  have hdr := r.header
  exact ⟨⟨⟨(keep 220 (by decide)).trans hdr.qnum, (keep 221 (by decide)).trans hdr.qden,
    (keep 222 (by decide)).trans hdr.cnum, (keep 223 (by decide)).trans hdr.cden,
    (keep 224 (by decide)).trans hdr.precision⟩,
    (keep 230 (by decide)).trans hdr.mode, (keep 231 (by decide)).trans hdr.lower,
    (keep 232 (by decide)).trans hdr.cells, (keep 233 (by decide)).trans hdr.indexBits,
    (keep 234 (by decide)).trans hdr.coinBits, (keep 235 (by decide)).trans hdr.attempts,
    (keep 236 (by decide)).trans hdr.total⟩, (keep 225 (by decide)).trans r.cursor,
    fun i => (keep (src + i.val) (by omega)).trans (r.data i)⟩

theorem Position.control (r : Position src x d l a m) (high : 257 < src) :
    Position src x d l a (m.update ctl 1) :=
  ⟨resident_frame high r.resident ((SameOutside.refl _ _).update
    (Finset.mem_union_left _ Attempt.control_mem) 1), r.regs.control⟩

theorem Position.pending (r : Position src x d l none m)
    (fr : SameOutside (Roll.writes ∪ Attempt.writes) m n) : Pending c d l n := by
  have keep (i : ℕ) (hi : 244 ≤ i ∧ i ≤ 246) : n i = m i :=
    fr i (by rw [Finset.mem_union, Roll.writes_spec, Attempt.mem_writes]; omega)
  exact ⟨(keep 244 (by decide)).trans r.regs.scalar, (keep 245 (by decide)).trans r.regs.guard,
    (keep 246 (by decide)).trans r.regs.counter⟩

theorem start_exact (b : Bounds W q c w p src) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    Exact W (block initOps) m 4 auxWrites (Position src x 0 (attempts p) none) := by
  have fields := Setup.header_bits b.positive b.qbits b.cbits b.precision hdr
  obtain ⟨n, path, reg, fr, wr⟩ := init_exact b.room hdr
    ((fields 230 (by decide) (by decide)).trans b.small)
    ((fields 235 (by decide) (by decide)).trans b.small)
  exact ⟨n, path, ⟨resident_frame b.high (Roll.Resident.start hdr base tags)
    (fr.mono Finset.subset_union_right), reg⟩, fr, wr⟩

end CVPRelease.ScalarLoop
