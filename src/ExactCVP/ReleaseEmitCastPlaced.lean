import ExactCVP.ReleaseEmitCastLayout

/-!
# The public initializer and its functional continuation

The initializer's 87 instructions end at the returned state. The
subsequent forest law reads that state's registers. Its evaluation is
separate from the time and write bounds of the initializer.
-/

namespace CVPRelease.EmitCast

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ForestArgs (emitArgs rowWords)
open SpineLaw (Rows depth confidence)
open GDD.Prob (iidList)
open RecPlan (fair)

variable {p l n f : ℕ} (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ)
    (child : Rows (l-(Projector.step B v n).cut.val)) {m : Memory}

/-- The recorded index and depth choose the reader. The child coordinates
are the original signed coefficients, advanced by the actual cut. -/
def liveReader (n : ℕ) (xs : Rows (l-(Projector.step B v n).cut.val))
    (m : ℕ → ℤ) : TableReader.Reader 0 l :=
  let z := Projector.step (widen B) v n
  SeriesRows.prepare (widen B) (Nat.le_of_lt_succ z.cut.isLt) y v n
    (m 144).toNat ((m 102).toNat+1) (childRows B v n xs)

theorem live_eq (h : ForestArgs.Live (emitArgs n l (Projector.step B v n).index f) m) :
    liveReader B y v n child m = prepared B y v n child := by
  have i : (m 144).toNat = (Projector.step (widen B) v n).index := by
    rw [h.index, Int.toNat_natCast, (window B v n).1]; rfl
  have j : (m 102).toNat = depth n (Projector.step (widen B) v n).index := by
    rw [h.inner, Int.toNat_natCast, (window B v n).1]; rfl
  rw [liveReader, i, j]
  rfl

/-- All four schedule values are read from the same returned memory.
Register 143 is the cap parameter and 116 is the computed cap. -/
theorem header_emit (h : ForestArgs.Live (emitArgs n l (Projector.step B v n).index f) m) :
    let r := liveReader B y v n child m
    let j := (m 102).toNat
    let a := (m 143).toNat
    let w := (m 25).toNat
    let R := (m 119).toNat
    let trees := iidList (SplitPaths.tree j a w r.read) R
    let rows := trees.map (fun ts => finish B y target n ts.flatten)
    (m 103).toNat = Front.arrivals (15*0+l) 0 w ∧
      (m 116).toNat = Front.cap a 0 w ∧
      ForestArgs.tapeSize m r.count = Front.totalBits 0 l (15*0+l) j w r.count R ∧
      rows = ForestArgs.emitFrom fair m B y v target n child ∧
      rows = RecPlan.emit fair B y v target n (confidence n) child := by
  have eq : ForestArgs.emitFrom fair m B y v target n child =
      RecPlan.emit fair B y v target n (confidence n) child :=
    (ForestArgs.auxiliary_emit fair B y v target h child).symm
  dsimp only
  rw [eq, live_eq B y v child h, h.inner, h.exponent, h.pad, h.remaining, h.records, h.limit]
  simp only [Int.toNat_natCast]
  have countEq := (bits B y v child h.toHeader).2.1
  have law := public_emit B y v target n child
  exact ⟨congrArg (fun k => Front.arrivals k 0 (Regime.pad n)) (rank l).symm,
    rfl, countEq, law, law⟩

/-- The allocated buffer suffices before and after the global selection
for every supported chronological history. -/
theorem fits (h : ForestArgs.Header (emitArgs n l (Projector.step B v n).index f) m)
    {ts : List (Rows (15*0+l))}
    (support : ts ∈ (iidList (SplitPaths.tree (depth n (Projector.step B v n).index)
      l (Regime.pad n) (prepared B y v n child).read)
      (Cover.repetitions l (Regime.pad n) (confidence n))).support) :
    let xs := ts.flatten
    let ys := finish B y target n xs
    ts.length = (m 119).toNat ∧ ForestArgs.FitsOutput m xs ∧
      ys.Sublist (lowerRows xs) ∧ ForestArgs.FitsOutput m ys := by
  intro xs ys
  let R := Cover.repetitions l (Regime.pad n) (confidence n)
  let j := depth n (Projector.step B v n).index
  let w := Regime.pad n
  let r := prepared B y v n child
  have len : ts.length = R := by
    rw [← Routed.same_iid] at support
    exact CVP.Poisson.iid_length _ _ _ support
  have mem : xs ∈ ((iidList (SplitPaths.tree j l w r.read) R).map List.flatten).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨ts, support, rfl⟩
  rw [← SplitPaths.forest] at mem
  obtain ⟨t, _, e⟩ := (PMF.mem_support_map_iff ..).mp mem
  have le : xs.length ≤ (emitArgs n l (Projector.step B v n).index f).slots := by
    rw [← e]
    exact Front.execute_length ..
  have kept : ys.Sublist (lowerRows xs) := by
    unfold ys
    rw [finish_eq]
    exact TableRows.select_sublist ..
  have smaller := kept.length_le.trans ((lower_count _).trans_le le)
  have room : ForestArgs.FitsOutput m (lowerRows xs) :=
    h.fits (xs := lowerRows xs) ((lower_count _).trans_le le)
  rw [ForestArgs.FitsOutput, lower_count, lower_words] at room
  exact ⟨by rw [h.remaining, Int.toNat_natCast]; exact len, room, kept, h.fits smaller⟩

/-- Actual fixed text, at an arbitrary location and with arbitrary old
workspace. There is one return state for every compatible host. -/
theorem placed {s : State} (hn : 0 < n) (hf : 256 < f) (awake : s.halted = false)
    (input : ForestArgs.Input (emitArgs n l (Projector.step B v n).index f) s.mem) :
    let x := emitArgs n l (Projector.step B v n).index f
    let W := ForestArgs.window x
    let k := ForestArgs.ticks x
    let E := ForestArgs.writes
    Runs W ForestArgs.text s.mem k E (ForestArgs.Handoff x s.mem) ∧
    ∃ z, ∀ P : Program, At P s.pc (ForestArgs.image s.pc) →
      ForestArgs.Returned P s x z ∧ ForestArgs.Handoff x s.mem z.mem ∧
      PrefixIn ForestArgs.text s.mem k E ∧ SameOutside E s.mem z.mem ∧
      run P k s = PMF.pure z ∧ z.pc = s.pc+87 ∧ z.halted = false ∧
      z.time ≤ s.time + ForestArgs.timeBudget x s.pc ∧
      (∀ a, 256 < a → z.mem a = s.mem a) ∧
      ∀ (y : Fin p → ℚ) (target : ℚ) (xs : Rows (l-(Projector.step B v n).cut.val)),
        let r := liveReader B y v n xs z.mem
        let trees := SplitPaths.tree (z.mem 102).toNat (z.mem 143).toNat (z.mem 25).toNat r.read
        (iidList trees (z.mem 119).toNat).map (fun ts => finish B y target n ts.flatten) =
          RecPlan.emit fair B y v target n (6+Regime.logarithm n) xs := by
  intro x W k E
  have valid : x.Valid := ForestArgs.emit_valid hn
  obtain ⟨z, host⟩ := ForestArgs.uniform awake valid input
  refine ⟨ForestArgs.handoff_runs (ForestArgs.room x) valid hf input, z, fun P code => ?_⟩
  have h := host P code
  exact ⟨h, h.handoff valid hf, h.pre, h.frame, h.law, h.pc, h.live, h.time, h.high,
    fun y target xs => (header_emit B y v target xs h.result).2.2.2.2⟩

#print axioms liveReader
#print axioms ForestArgs.text
#print axioms ForestArgs.image
#print axioms live_eq
#print axioms header_emit
#print axioms fits
#print axioms placed

end CVPRelease.EmitCast
