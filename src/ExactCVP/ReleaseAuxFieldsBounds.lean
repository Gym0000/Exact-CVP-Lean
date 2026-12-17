import ExactCVP.ReleaseAuxFieldsReserve

/-! # A common width for every scalar used by the auxiliary layer -/

namespace CVPRelease.AuxFields

open LinftySVP.Algorithm (Program State)
open RootReturn (Data)
open ListSpine (variance desc Descent)
open RiseLoop (Request free base)
open SpineLaw (Table)
open AuxEntry (Job Valid plan)
open AuxSeal (args)
open CVP.Parameters (Cost HasRate)
open LinkRate (rank_rate scale_rate const_rate)

/-- A single allowance fixed before choosing a descent, an ordinal, a host
address, or a supported child. The last 21 bits cover relocation from the
reader entry to the slot and then to the shared chart. -/
def width (n L b : ℕ) :=
  let w := sourceBits n L b
  b + InputBounds.W L + LayerPrice.cursor b + reserveBits n b + (10*n+11) +
    RisePrice.wordBits w + movingBits w b + (w+21)

theorem width_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => width n L (B n L)) 0 := by
  have hw := sourceBits_rate hb
  have rows := (scale_rate 10 rank_rate).add (const_rate 11)
  have first := ((hb.add InputBounds.W_rate).add (LayerPrice.cursor_rate hb)).add
    (reserveBits_rate hb)
  exact (((first.add rows).add (RisePrice.wordBits_rate hw)).add
    (movingBits_rate hw hb)).add (hw.add (const_rate 21))

theorem lt_width (n L b : ℕ) : b < width n L b := by
  dsimp only [width]
  omega

theorem roots_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => AuxScalar.wide (width n L (B n L))) 0 :=
  AuxScalar.wide_rate (width_rate hb)

theorem amount_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => AuxScalar.amount (width n L (B n L))) 0 :=
  AuxScalar.rate (width_rate hb)

section Arrays

variable {m n b w pc : ℕ} {j : Job m n}

/-- Widen the existing integer arrays without changing any input, location,
cut, or dependent row type. -/
theorem widen (arrays : AuxScalar.ArrayBounds j pc b) (le : b ≤ w) :
    AuxScalar.ArrayBounds j pc w := by
  have s := arrays.shape
  have c := arrays.current
  exact ⟨⟨s.ambient.trans le, s.original.trans le, s.rank.trans le, s.split.trans le,
      s.exponent.trans le, s.index.trans le, s.confidence.trans le, s.cut.trans le,
      s.frontier.trans le, s.partition⟩,
    arrays.columns.widen le, arrays.denominator.trans le, arrays.numerator.trans le,
    arrays.divisor.trans le, fun i k => (arrays.children i k).trans le, arrays.count.trans le,
    ⟨c.scale.trans le, fun i => (c.before i).trans le, fun i => (c.target i).trans le,
      fun i k => (c.entry i k).trans le⟩,
    arrays.colsPtr.trans le, arrays.childPtr.trans le, arrays.cachePtr.trans le,
    arrays.position.trans le⟩

/-- The numerical allocation and its binary length refer to the very plan
used by the installed code. The factor for the empty table is one. -/
theorem capacity (ok : Valid j) (arrays : AuxScalar.ArrayBounds j pc b) :
    (plan ok).next ≤ j.afterCache + (j.rows.length+1)*LayerPrice.S b ∧
    (plan ok).next.size ≤ LayerPrice.cursor b :=
  ⟨(LayerPrice.capacity ok.context arrays.shape).2.2.2,
    (LayerPrice.cursor_le ok.context arrays.shape arrays.count).2⟩

end Arrays

variable {m n H g a L b i unit grow : ℕ} {D : Data m n} {P : Program} {s v u : State}
  {back : List (Spine.Frame n)} {hi : i+1 < (desc D H g a).frames.length} {xs : Table}

/-- Every old address, every child cell and the new nine-word frame lie
below the end of the cache. The estimate on this interval uses only the
original wire, placement, and the binary size of the growth allowance. -/
theorem addresses (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (high : 265 ≤ base u.mem)
    (limit : free u.mem ≤ (desc D H g a).firstFree + n*grow)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (pc : v.pc.size ≤ b) (growth : grow.size ≤ b) :
    let j := popped D H g a i hi xs u
    265 ≤ j.child ∧ j.child + xs.length*j.cur.remaining ≤ free u.mem ∧
    j.free = free u.mem + 9 ∧
    (∀ r ≤ j.afterCache, r.size ≤ width n L b) ∧
    RiseFrame.savedWidth u.mem ≤ width n L b := by
  intro j
  have c := conditions h original hd hh pc
  have act := RisePrice.active c req limit
  have ok : Valid j := (AuxRequest.facts h.original req high).1
  have fit := act.fit
  rw [act.rank] at fit
  have last : j.afterCache.size ≤ movingBits (sourceBits n L b) b :=
    after_cache c act growth j.cur.start
  have front : j.free = free u.mem + 9 := rfl
  refine ⟨ok.childHigh, fit, front, fun r hr => (Nat.size_le_size hr).trans (last.trans ?_),
    (saved_width act).trans ?_⟩
  all_goals dsimp only [width]; omega

/-- The two external size inputs concern only the arrays and the binary
length of the nonempty reader's tape. In particular no width of a root,
PC in the body, projected rational field or allocation result is required. -/
theorem bounds (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (high : 265 ≤ base u.mem)
    (limit : free u.mem ≤ (desc D H g a).firstFree + n*grow)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (pc : v.pc.size ≤ b)
    (arrays : AuxScalar.ArrayBounds (popped D H g a i hi xs u) (u.pc+31) b)
    (tape : Tape (AuxRequest.facts h.original req high).1 b) :
    AuxScalar.Bounds (AuxRequest.facts h.original req high).1 (u.pc+31) (width n L b) := by
  let j := popped D H g a i hi xs u
  let ok : Valid j := (AuxRequest.facts h.original req high).1
  have act := active h req limit original hd hh pc
  have r : AuxEntry.Record j u.mem := (AuxRequest.facts h.original req high).2
  have margin := (published act r).2
  have e : SpineBudget.Emission n D.d j.parent j.cur (args ok) :=
    emission req act (AuxSeal.next ok + 8)
  obtain ⟨wire, varianceBits⟩ := projection h original hi xs u
  obtain ⟨_, _, count, slots, _, _⟩ := counters e
  have address := (capacity ok arrays).2
  have code : (u.pc+31+1082).size ≤ sourceBits n L b + 21 :=
    AuxRate.offset (pc := u.pc) (j := 31+1082) act.pc (by decide)
  have room := reserve e tape
  have fromRecord : RisePrice.wordBits (sourceBits n L b) ≤ width n L b := by
    dsimp only [width]
    omega
  refine ⟨widen arrays (lt_width ..).le, address.trans ?_,
    ⟨margin.num.trans fromRecord, margin.den.trans fromRecord⟩, code.trans ?_,
    wire.trans ?_, varianceBits.trans ?_, room.trans ?_, count.trans ?_, slots.trans ?_⟩
  all_goals dsimp only [width]; omega

#print axioms width
#print axioms width_rate
#print axioms lt_width
#print axioms roots_rate
#print axioms amount_rate
#print axioms widen
#print axioms capacity
#print axioms addresses
#print axioms bounds

end CVPRelease.AuxFields
