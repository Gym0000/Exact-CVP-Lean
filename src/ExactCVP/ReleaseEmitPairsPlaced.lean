import ExactCVP.ReleaseEmitPairsFootprint

/-!
# Placed execution, exact clock count and logarithmic charge

The local width can be chosen independently of any extra payload space
provided by a caller. The same state and charged clock are obtained with
the smaller envelope, by determinism of the physical run.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {p : Bases} {u n h w b D L : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}
    {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}

def priced (W : Window) (w b D : ℕ) : Window := { W with width := payload w b D }

def logCharge (hi L w b D : ℕ) : ℕ :=
  let A := ScalarBounds.bits (max hi L)
  1 + 3*A + Nat.pow (payload w b D + A + 3) 2

theorem priced_unit (W : Window) (L w b D : ℕ) :
    (priced W w b D).unit L = logCharge W.hi L w b D := by
  simp [Window.unit, priced, Window.env, price, logCharge, ScalarBounds.bits_eq_size,
    LinftySVP.Algorithm.addressBits, FasterSVP.RAM.bitsN, Nat.add_assoc, Nat.pow_eq]

theorem Layout.priced (lay : Layout W p u n h) (w b D : ℕ) :
    Layout (EmitPairs.priced W w b D) p u n h :=
  ⟨lay.xHigh, lay.rHigh, lay.hitsHigh, lay.outXHigh, lay.outRHigh,
    lay.xEnd, lay.rEnd, lay.hitsEnd, lay.outXEnd, lay.outREnd, lay.separate, lay.dest⟩

/-- The address allowance already covers every ID and hit index, even
when many more hits than input rows are materialized. -/
theorem Layout.addresses (lay : Layout W p u n h) (L : ℕ) :
    max u.size h.size ≤ LinftySVP.Algorithm.addressBits (max W.hi L) :=
  max_le (Nat.size_le_size (lay.ids.trans (le_max_left _ _)))
    (Nat.size_le_size (lay.count.trans (le_max_left _ _)))

/-- All fields refer to the same returned state and exact number of steps. -/
structure Placed (W : Window) (L : ℕ) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D w b : ℕ) (z : LinftySVP.Algorithm.State) : Prop where
  trace : Trace W emitPairs s.mem z.mem (ticks n hs.length) (writes p n hs.length)
    (schedule p X R hs D)
  returned : Groups.Returned W L P s emitPairs (ticks n hs.length) (writes p n hs.length)
    (Result p X R hs D w b) z (ticks n hs.length)
  sameRun : Runs W emitPairs s.mem (ticks n hs.length) (writes p n hs.length)
    (fun v => v = z.mem ∧ Result p X R hs D w b v)
  saved : ∀ j ≤ ticks n hs.length, ∀ v ∈ (LinftySVP.Algorithm.run P j s).support,
    Preserved p u n hs.length s.mem v.mem ∧ Input p X R hs D v.mem
  fetches : LocalSteps P s (ticks n hs.length)
  observed : Chunks.Follows P s (schedule p X R hs D)
  reads : ReadBound P s p n hs

theorem emitPairs_placed (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width)
    (live : s.halted = false) (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc))
    (limit : s.pc + 45 ≤ L) : ∃ z, Placed W L P s p X R hs D w b z := by
  obtain ⟨v, path, res⟩ := emitPairs_exact lay data pos fit wide
  obtain ⟨z, mem, pc, running, charged⟩ := path.steps s rfl
  subst v
  have span := charged P live code L limit
  have prefixWrites := path.writes P s rfl live code
  refine ⟨z, path, ⟨pc, running live, span, le_rfl, span.time, res, path.frame, path.writes,
    prefixWrites⟩, path.toExactRun.runs ⟨rfl, res⟩, ?_, path.reads P s rfl live code,
    path.observed P s rfl live code, read_bound lay data fit path live code⟩
  intro j hj y hy
  have fr := prefixWrites.frame j hj y hy
  exact ⟨preserved lay fr, data.keep lay fr⟩

/-- A bound using only the live numerical widths, the address ceiling and
the jump limit. The caller's original window can be arbitrarily wider. -/
theorem Placed.reprice (path : Placed W L P s p X R hs D w b z)
    (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (fit : Widths w b X R) (live : s.halted = false)
    (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc)) (limit : s.pc+45 ≤ L) :
    Span (priced W w b D) L P s z (ticks n hs.length) := by
  obtain ⟨y, small⟩ := emitPairs_placed (lay.priced w b D) data path.returned.value.positive
    fit le_rfl live code limit
  have eq : z = y := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← small.returned.span.run, path.returned.span.run]
    simp)
  exact eq.symm ▸ small.returned.span

structure Physical (W : Window) (L : ℕ) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D w b : ℕ) (z : LinftySVP.Algorithm.State) : Prop
    extends Placed W L P s p X R hs D w b z where
  exactCount : ticks n hs.length = 7 + hs.length*(27+13*n)
  bound : ticks n hs.length ≤ 27*((n+1)*hs.length+1)
  tight : Span (priced W w b D) L P s z (ticks n hs.length)
  charge : z.time ≤ s.time + logCharge W.hi L w b D * ticks n hs.length
  space : (writes p n hs.length).card = 15+(hs.length*n+hs.length)
  words : WordsAt z.mem p.outX (cw (hs.map (pair X))) ∧
    WordsAt z.mem p.outR (hs.map fun t => (route R D t : ℤ))

theorem physical (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width)
    (live : s.halted = false) (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc))
    (limit : s.pc+45 ≤ L) : ∃ z, Physical W L P s p X R hs D w b z := by
  obtain ⟨z, path⟩ := emitPairs_placed lay data pos fit wide live code limit
  have small := path.reprice lay data fit live code limit
  exact ⟨z, path, (rate ..).1, (rate ..).2, small, by rw [← priced_unit]; exact small.time,
    writes_size lay, path.returned.value.words⟩

theorem Physical.time_bound (path : Physical W L P s p X R hs D w b z) :
    z.time ≤ s.time + logCharge W.hi L w b D * (27*((n+1)*hs.length+1)) :=
  path.charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ path.bound) _)

theorem Physical.untouched (path : Physical W L P s p X R hs D w b z)
    {q : ℕ} (high : 256 < q) (unused : ¬Requested p n hs q) (outside : q ∉ outputs p n hs.length) :
    AtSteps P (ticks n hs.length) s (fun a op => q ∉ memoryAddresses a op) :=
  path.reads.untouched path.returned.writes high unused outside

#print axioms logCharge
#print axioms emitPairs_placed
#print axioms physical
#print axioms Physical.untouched

end CVPRelease.EmitPairs
