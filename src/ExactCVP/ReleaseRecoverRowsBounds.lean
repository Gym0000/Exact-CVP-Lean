import ExactCVP.ReleaseRecoverRowsHalt

/-! # Physical ID interpretation, output widths, and the combined price -/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)

variable {a b c n q d w v B N K : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s t : State} {H Z : Program} {T : ℕ → ℕ}
  {x : Exit (TripleIndex a b c)}
open CVP.Parameters (Schedule block Fits)
variable {plan : Schedule} {ρ δ : ℝ}

variable {m : Memory} {pad : ℕ}

/-- Look up two physical ID words and dereference each with stride n.
The range component also excludes negative encodings of row IDs. -/
def PairAt (m : Memory) (base q n pos : ℕ) (pair : Coeff n × Coeff n) : Prop :=
  let left := m pos
  let right := m (pos+1)
  (0 ≤ left ∧ left < (q : ℤ)) ∧ (0 ≤ right ∧ right < (q : ℤ)) ∧
  Edge.RowAt m (base + left.toNat*n) pair.1 ∧ Edge.RowAt m (base + right.toNat*n) pair.2

theorem Ready.lookup (r : Ready L pad w D R h m) :
    (∀ i, PairAt m L.x q n (L.mid + i.val*2) (R.midPair i)) ∧
    (∀ j, PairAt m L.x q n (L.diff + j.val*2) (R.diffPair j)) := by
  constructor
  · intro i
    simp only [PairAt,(r.data.mid i).1,(r.data.mid i).2,Int.toNat_natCast,← r.represents.mid]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,r.data.x _,r.data.x _⟩
  · intro j
    simp only [PairAt,(r.data.diff j).1,(r.data.diff j).2,Int.toNat_natCast,← r.represents.diff]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,r.data.x _,r.data.x _⟩

theorem Ready.sourceBits (r : Ready L pad w D R h m) : R.SourceBits w := by
  refine ⟨fun i => ?_,fun j => ?_,r.width.other⟩
  · rw [← r.represents.mid]
    exact ⟨r.width.x _,r.width.x _⟩
  · rw [← r.represents.diff]
    exact ⟨r.width.x _,r.width.x _⟩

/-- The original coefficient bound gives a sharper estimate for stored
words than the common bound used inside the arithmetic block. -/
theorem Output.width {u : Memory} (o : Output L pad w D R h p m u) (i : Fin n) :
    LinftySVP.Algorithm.bits (u (L.dst + i.val)) ≤ w+2 := by
  rw [o.stored i]
  exact R.decode_bits o.data.width.shift o.data.sourceBits p i

/-- Optional derivation of the search width from the wire when one of
the two translates carries the target. The decoder needs no such hypothesis. -/
theorem Ready.searchWidth (r : Ready L pad w D R h m)
    (A : Spec.Basis d n) {t t₁ t₂ : Fin d → ℚ} (place : Twice.Placement t t₁ t₂) :
    FullTile.Bounds (3*(Spec.cvpBits A t).length + w + 3)
      (R.input (Twice.prepare A t t₁ t₂) h) := by
  obtain ⟨x,y,z⟩ := R.row_bits A place r.width.shift r.sourceBits
  exact ⟨x,y,z⟩

/-- One uniform polynomial accounts for decoding, including its loop and
the placement in the search caller. -/
def overhead (w A n : ℕ) := unitCost w A * (39*(n+1))

theorem decoder_paid (pad q c w pc n : ℕ) :
    let A := pad.size + q.size + c.size + pc.size + 7
    ticks n ≤ overhead w A n ∧ (budget n pad q c w pc).time ≤ overhead w A n := by
  intro A
  refine ⟨?_,(linear n pad q c w pc).2⟩
  exact le_trans (show ticks n ≤ 39*(n+1) by unfold ticks; omega)
    (Nat.le_mul_of_pos_left _ (show 0 < unitCost w A by unfold unitCost; omega))

/-- Both bounds include room for a final halt. The search term retains the
exact number of scheduled blocks and the surcharge occurs only once. -/
theorem Start.paid (init : Start l v B C L w D R h s) (plan : Schedule) (K : ℕ) (Z : Program) :
    let k := (Split.schedule a b c (2^block n)).length
    let A := l.pad.size + q.size + c.size + (entry s.pc Z).size + 7
    let limit := Rectangle.factor K v n d B s.pc Z * (Meter.tile plan n * k) + overhead w A n
    totalTicks plan K v n d B s.pc Z.length a b c + 1 ≤ limit ∧
    totalTime plan K v n d B s.pc Z a b c l q w + 1 ≤ limit := by
  intro k A limit
  have pos : ScheduleRAM.Positive a b c (2^block n) :=
    ⟨R.hu,R.hv,R.hw,Nat.two_pow_pos _⟩
  obtain ⟨ts,ps⟩ := Rectangle.paid init.search.sources.layout init.search.sizes pos plan v K s.pc Z
  obtain ⟨td,pd⟩ := decoder_paid l.pad q c w (entry s.pc Z) n
  constructor
  · rw [totalTicks,Nat.add_right_comm]
    exact Nat.add_le_add ts td
  · rw [totalTime,Nat.add_right_comm]
    exact Nat.add_le_add ps pd

#print axioms Ready.lookup
#print axioms Output.width
#print axioms Ready.searchWidth
#print axioms overhead
#print axioms decoder_paid
#print axioms Start.paid

end CVPRelease.RecoverRows
