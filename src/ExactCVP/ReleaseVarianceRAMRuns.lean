import ExactCVP.ReleaseVarianceRAMScan
import ExactCVP.ReleaseVarianceRAMReserve

/-! # Physical preparation for an arbitrary integer table -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open IntegerReverse (tapeBits)

structure Output {k : ℕ} (x : Data k) (a : Bases) (H p : ℕ) (m : Memory) : Prop
    extends Scanned x a H m where
  input : Input x a p m
  stride : m 254 = (tapeBound (x.peak k) p : ℤ)
  total : m 213 = (tapeBits k (x.peak k) p : ℤ)

variable {W : Window} {m : Memory} {k H p : ℕ} {x : Data k} {a : Bases}

/-- A single, coin-free run with no requirements on the initial scratch,
destination, stride, maximum, lengths or total reservation. -/
theorem runs (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H) :
    Runs W text m (ticks k H) (writes a.qs k) (Output x a H p) := by
  apply (scan_run l h fit).seq
  intro u f out
  have src := h.frame l.toSeparate (f.mono (scan_sub ..))
  apply (reserve_run l.room l.word out.prog.small src.prec out.prog.peak src.cut).result
  rintro v g ⟨stride, total⟩
  refine ⟨⟨?_, ⟨(g 211 (by decide)).trans out.prog.index,
    (g 210 (by decide)).trans out.prog.counter, (g 212 (by decide)).trans out.prog.peak,
    out.prog.small⟩⟩, h.frame l.toSeparate (frame_union_trans f g), stride, total⟩
  intro i j
  have := l.qsHigh
  refine (g _ ?_).trans (out.pairs i j)
  simp only [reserveWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Only the input words and separation are needed in the intrinsic window. -/
theorem intrinsic_run (sep : Separate a k) (h : Input x a p m) :
    Runs (window a k x.fieldBits p) text m (ticks k x.fieldBits) (writes a.qs k)
      (Output x a x.fieldBits p) :=
  runs (tight sep _ _) h le_rfl

theorem Output.maximum (o : Output x a H p m) :
    m 212 = (RationalReader.maximum (fun i => ratBits (x.q i)) : ℤ) := by
  rw [o.prog.peak, x.peak_full]

theorem Output.sizes (o : Output x a H p m) :
    (∀ i, ratBits (x.q i) ≤ x.peak k) ∧ x.peak k ≤ rawWidth H ∧
      bits (m 254) ≤ width k H p ∧ bits (m 213) ≤ width k H p := by
  rw [o.stride, o.total, Setup.bits_nat, Setup.bits_nat]
  exact ⟨fun i => x.peak_le.mp le_rfl i i.isLt, o.prog.small, stride_bits o.prog.small k p⟩

/-- Caller-owned controls of the reverse sampler. Its remaining registers
are either part of Input or initialized here. -/
structure Controls (b : ReverseRAM.Bases) (n : ℕ) (m : Memory) : Prop where
  dim : m 248 = (n : ℤ)
  rows : m 249 = (b.rows : ℤ)
  vec : m 250 = (b.vec : ℤ)
  tape : m 253 = (b.src : ℤ)

variable {n : ℕ} {b : ReverseRAM.Bases} {u : Memory}

theorem Controls.frame (c : Controls b n m) (sep : Separate a k)
    (fr : SameOutside (writes a.qs k) m u) : Controls b n u := by
  have hi := sep.qsHigh
  exact ⟨(fr 248 (by rw [mem_writes]; omega)).trans c.dim,
    (fr 249 (by rw [mem_writes]; omega)).trans c.rows,
    (fr 250 (by rw [mem_writes]; omega)).trans c.vec,
    (fr 253 (by rw [mem_writes]; omega)).trans c.tape⟩

theorem Output.header (o : Output x a H p m) (eq : a.qs = b.qs) (c : Controls b n m) :
    WordsAt m 248 (ReverseRAM.header b n k (x.peak k) p) :=
  ReverseRAM.header_iff.mpr ⟨c.dim, c.rows, c.vec, o.input.cut,
    by rw [o.input.dst, eq], c.tape, o.stride, o.input.prec⟩

open CVP.BinaryFiber LevelReuse

/-- Direct cache entry point, without any assumption on how the cache was built. -/
theorem cache_run {d r J : ℕ} {C : Cache (15*d+r)} {M : Maps (15*d) r}
    {hk : k ≤ 15*d+r} {Q : ℚ} (sep : Separate a k) (h : Input (fields C M J hk Q) a p m) :
    let H := (fields C M J hk Q).fieldBits
    let q := widths C M J hk Q
    let w := RationalReader.maximum (fun i => ratBits (q i))
    Runs (window a k H p) text m (ticks k H) (writes a.qs k) (fun u =>
      (∀ i : Fin k, WordsAt u (a.qs+2*i.val) (qw (q i))) ∧
      u 212 = (w : ℤ) ∧ u 254 = (tapeBound w p : ℤ) ∧ u 213 = (tapeBits k w p : ℤ) ∧
      w ≤ rawWidth H ∧ Input (fields C M J hk Q) a p u) := by
  intro H q w
  apply (intrinsic_run sep h).result
  intro v _ o
  have eq : (fields C M J hk Q).peak k = w := by
    rw [Data.peak_full, fields_q]
  rw [← eq]
  refine ⟨?_, o.prog.peak, o.stride, o.total, o.prog.small, o.input⟩
  intro i
  rw [show q = (fields C M J hk Q).q from (fields_q ..).symm]
  exact o.pairs i

#print axioms runs
#print axioms intrinsic_run
#print axioms cache_run
#print axioms Output.header
#print axioms Output.sizes

end CVPRelease.VarianceRAM
