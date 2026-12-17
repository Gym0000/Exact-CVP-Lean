import ExactCVP.ReleaseForestArgsBatch

/-!
# Specializing the two calls

The list confidence is four. Its two spare bits pass to the recursive builder,
which adds the logarithm of the original rank once. In particular a zero cut
does not turn an internal call into an original-rank call.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP CVP.IntegerAveraging

/-- Original-rank list entry. -/
def listArgs (n d a i f : ℕ) : Args := ⟨n,n,d,a,i,4,f,false⟩

/-- Internal table entry. The confidence here precedes the logarithmic increment. -/
def emitArgs (n l i f : ℕ) : Args := ⟨n,l,0,l,i,6,f,true⟩

variable {n l d a i f p t B : ℕ} {m : Mem} {P : Program} {s : State}

theorem list_valid (hn : 0 < n) (hd : 15*d ≤ n) : (listArgs n d a i f).Valid := ⟨hn, hd⟩

theorem emit_valid (hn : 0 < n) : (emitArgs n l i f).Valid := ⟨hn, Nat.zero_le _⟩

theorem list_reps : (listArgs n d a i f).reps = ForestInput.count n 4 := rfl

theorem emit_reps : (emitArgs n l i f).reps =
    Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n) := rfl

theorem emit_caps :
    (emitArgs n l i f).arrivals = 2^(l+4*Regime.pad n) ∧
    (emitArgs n l i f).cap = 2^(l+4*Regime.pad n) := TableRows.caps l (Regime.pad n)

theorem list_placed (code : At P s.pc (image s.pc)) (live : s.halted = false)
    (hn : 0 < n) (hd : 15*d ≤ n) (hf : 256 < f) (input : Input (listArgs n d a i f) s.mem) :
    ∃ z, Returned P s (listArgs n d a i f) z ∧
      Handoff (listArgs n d a i f) s.mem z.mem ∧
      z.mem 119 = ForestInput.count n 4 ∧
      z.mem 113 = ((f + ForestInput.count n 4 * Front.cap a d (Regime.pad n) * n : ℕ) : ℤ) := by
  obtain ⟨z, h⟩ := placed code live (list_valid hn hd) input
  exact ⟨z, h, h.handoff (list_valid hn hd) hf, h.result.remaining, h.result.free⟩

theorem emit_placed (code : At P s.pc (image s.pc)) (live : s.halted = false)
    (hn : 0 < n) (hf : 256 < f) (input : Input (emitArgs n l i f) s.mem) :
    ∃ z, Returned P s (emitArgs n l i f) z ∧
      Handoff (emitArgs n l i f) s.mem z.mem ∧
      z.mem 119 = Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n) ∧
      z.mem 113 = ((f + Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n) *
        2^(l+4*Regime.pad n) * l : ℕ) : ℤ) := by
  obtain ⟨z, h⟩ := placed code live (emit_valid hn) input
  exact ⟨z, h, h.handoff (emit_valid hn) hf, h.result.remaining, h.result.free⟩

/-- The actual rational search supplies a legal nonzero index for every
positive original rank, also when the current matrix has no columns. -/
theorem chosen_index (A : Spec.Basis p l) (q : ℚ) (hn : 0 < n) :
    0 < (Projector.step A q n).index ∧
    (Projector.step A q n).index ≤ (Regime.logarithm n)^3 := by
  rw [Regime.logarithm_eq]
  have h := Pick.choose_min (Projector.squares A) q hn
  exact ⟨h.1, h.2.1⟩

theorem list_tape (h : Header (listArgs (15*d+t) d a i f) m) (B : ℕ) :
    tapeSize m B = Front.totalBits d t (15*d+t) (24*Regime.logarithm (15*d+t)*i-1)
      (Regime.pad (15*d+t)) B (ForestInput.count (15*d+t) 4) := by
  rw [h.tape_eq, show (listArgs (15*d+t) d a i f).tail = t from Nat.add_sub_cancel_left ..]
  rfl

theorem emit_tape (h : Header (emitArgs n l i f) m) (B : ℕ) :
    tapeSize m B = TableRows.tapeBits l (24*Regime.logarithm n*i-1) (Regime.pad n) B
      (Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n)) := h.tape_eq B

section Reference

variable {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M)

/-- Interpretation of the next pass on the actual memory. The limits,
depth, padding and repetition count are read from the return state.
The two callers use different postprocessing of the concatenated rows. -/
def fromHeader (m : ℕ → ℤ) (split : Front.Split d t l) (order : Front.Order d t l)
    (sample : Front.Sampler d t l B) (finish : List (Vec l) → List (Vec l)) :=
  let j := (m 102).toNat
  let w := (m 25).toNat
  let R := (m 119).toNat
  let len := Front.totalBits d t l j w B R
  (fun tape => finish ((Front.readHistory j w R sample tape).flatMap (consume m split order)))
    <$> supply len

theorem Live.fromHeader_eq {x : Args} (h : Live x m)
    (split : Front.Split x.d t x.l) (order : Front.Order x.d t x.l)
    (sample : Front.Sampler x.d t x.l B) (finish : List (Vec x.l) → List (Vec x.l)) :
    fromHeader supply m split order sample finish =
      (fun tape => finish (Front.execute split order x.j x.a x.w x.reps sample tape)) <$>
        supply (Front.totalBits x.d t x.l x.j x.w B x.reps) := by
  dsimp only [fromHeader]
  rw [h.inner, h.pad, h.remaining, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
    h.toHeader.consume_eq]
  rfl

/-- Specializing the rank transport used in the public list driver. -/
theorem raw_split (A : Spec.Basis p (15*d+t)) (y : Fin p → ℚ) (q : ℚ) (a : ℕ) :
    ForestInput.raw A y q supply d a 4 =
      Forest.program A y q supply (15*d+t) a (ForestInput.count (15*d+t) 4) 6 := by
  have pass : 15*d+(15*d+t-15*d) = 15*d+t := Nat.add_sub_of_le (Nat.le_add_right ..)
  have transport (k : ℕ) (e : 15*d+k = 15*d+t) :
      GeneralForest.castCall supply p d k (15*d+t) e =
        fun C u Q e R b => Forest.program C u Q supply (15*d+t) e R b := by
    have : k = t := Nat.add_left_cancel e
    subst k
    rfl
  rw [ForestInput.raw, GeneralForest.run, dite_eq_left pass, transport]

/-- The original forest uses the physical limits, the actual split order
and the series reader chosen after the child list is observed. -/
theorem list_raw (A : Spec.Basis p (15*d+t)) (y : Fin p → ℚ) (q : ℚ)
    (h : Live (listArgs (15*d+t) d a (Projector.step A q (15*d+t)).index f) m) :
    let n := 15*d+t
    let z := Projector.step A q n
    ForestInput.raw A y q supply d a 4 =
      (RecPlan.build supply n (6+Regime.logarithm n) A y q >>= fun child =>
        let reader := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) y q n
          z.index ((m 102).toNat+1) child
        fromHeader supply m Shear.splitCoeffs Shear.splitIndex reader.read id) := by
  intro n z
  rw [raw_split, Forest.program]
  apply congrArg (fun g => RecPlan.build supply n (6+Regime.logarithm n) A y q >>= g)
  funext child
  dsimp only
  rw [h.inner, Int.toNat_natCast]
  exact (h.fromHeader_eq supply (t := t) Shear.splitCoeffs Shear.splitIndex _ id).symm

/-- The projected call has no matrix entries. It reads the actual mark
reader and applies the single global selection pass after concatenation. -/
theorem auxiliary_emit (A : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ)
    (h : Live (emitArgs n l (Projector.step A v n).index f) m)
    (child : List (Vec (l-(Projector.step A v n).cut.val))) :
    let z := Projector.step A v n
    let reader := AuxReader.erase p l A z.cut.val (Nat.le_of_lt_succ z.cut.isLt) y v n
      z.index ((m 102).toNat+1) child
    let order := TableRows.standardOrder l
    RecPlan.emit supply A y v target n (6+Regime.logarithm n) child =
      fromHeader supply m (fun q i => q (order.invFun i)) order.toFun (fun _ => reader.sample)
        (TableRows.select (TableRows.score A y) (TableRows.margin n target)) := by
  rw [h.inner, Int.toNat_natCast]
  intro z reader order
  exact (h.fromHeader_eq supply (t := l) (fun q i => q (order.invFun i)) order.toFun
    (fun _ => reader.sample) (TableRows.select (TableRows.score A y) (TableRows.margin n target))).symm

end Reference

end CVPRelease.ForestArgs
