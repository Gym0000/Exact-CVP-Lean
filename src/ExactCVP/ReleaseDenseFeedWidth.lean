import ExactCVP.ReleaseDenseFeedSetup

/-! # Widths from the original mathematical inputs alone -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory State Program bits)
open Edge (TableAt RowAt Fits FitsTable)
open GroupBuild (regionWidth)
open ParityRows (magnitudeWidth)
open GroupGate (Data)

variable {m n w p k j L endPC : ℕ} {d : Source m n} {o : Side}
  {s z : Memory} {P : Program} {t : State}

theorem region_le (h : ∀ i < k, bits (s (p+i)) ≤ w) : regionWidth s p k ≤ w := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [regionWidth, GroupSlice.magnitudeBits_eq]
    exact max_le (ih (fun i hi => h i (by omega))) (h k (Nat.lt_succ_self _))

theorem row_le {x : Fin k → ℤ} (a : RowAt s p x) (b : Fits w x) :
    regionWidth s p k ≤ w := by
  apply region_le
  intro i hi
  exact (congrArg bits (a ⟨i, hi⟩)).le.trans (b ⟨i, hi⟩)

theorem table_le {x : Split.IntTable k j} (a : TableAt s p x) :
    regionWidth s p (k*j) ≤ magnitudeWidth x :=
  row_le (Edge.tableAt_iff_flat.mp a) (fun i => ParityRows.fits x i.divNat i.modNat)

def rowWidth (x : Fin k → ℤ) := magnitudeWidth (fun _ : Fin 1 => x)

theorem row_width {x : Fin k → ℤ} (a : RowAt s p x) :
    regionWidth s p k ≤ rowWidth x := row_le a (ParityRows.fits (fun _ : Fin 1 => x) 0)

namespace Source
variable (d : Source m n)

/-- The maximum binary magnitude of the five old arrays. -/
def magnitude :=
  max (max (magnitudeWidth (ScoreRAM.clearedX d.B d.t)) (rowWidth (ActualTags.bitLift d.w)))
    (max (rowWidth (ScoreRAM.clearedV d.B d.t)) (max (magnitudeWidth d.xs.get)
      (magnitudeWidth d.ys.get)))

/-- The dimensions enter the grouping loops. All counts, operands,
addresses, and code locations enter this parameter by binary width. -/
def scale (L endPC : ℕ) :=
  m + n + d.width + (d.F+m).size + d.magnitude + L.size + endPC.size

def factor := Meter.limit d.c n + d.xs.length + d.ys.length + 1

theorem factor_eq (o : Side) : (d.gate o).factor = d.factor := by
  cases o
  · rfl
  · change Meter.limit d.c n + d.ys.length + d.xs.length + 1 = _
    unfold factor
    omega

end Source

theorem signed_bound (a : Arrays d s) (fresh : Guest.Clean d.F s) (o : Side) :
    (d.gate o).width s ≤ d.magnitude := by
  have x := table_le a.xs
  have y := table_le a.ys
  have mat := table_le a.matrix
  have off := row_width a.shift
  have tgt := row_width a.target
  have zero : regionWidth s d.F m ≤ 0 := by
    apply region_le
    intro i _
    rw [fresh _ (Nat.le_add_right ..)]
    exact le_rfl
  cases o <;> simp only [Data.width, Data.sources, Data.u, Data.v, Source.gate,
    Side.pick, GroupBuild.signedWidth, Source.magnitude] <;> omega

/-- All hypotheses used to bound the variable GroupEntry price. -/
structure Sizes (D : Data m n) (s : State) (L endPC w : ℕ) : Prop where
  num : m ≤ w
  rank : n ≤ w
  count : D.u.size ≤ w
  other : D.v.size ≤ w
  frontier : D.p.size ≤ w
  quota : D.Q.size ≤ w
  divisor : D.c.h.size ≤ w
  entries : D.width s.mem ≤ w
  rows : magnitudeWidth D.xs.get ≤ w
  host : L.size ≤ w
  boot : (s.pc+778).size ≤ w
  dest : endPC.size ≤ w

theorem Ready.sizes (r : Ready d o s t.mem)
    (site : Guest.Placed P t.pc (GroupEntry.program endPC t.pc)) :
    Sizes (d.gate o) t P.length endPC (d.scale P.length endPC) := by
  have len : 778 < (GroupEntry.program endPC t.pc).length := by
    rw [GroupEntry.length]
    decide
  have fetch := site 778 len
  rw [List.getElem?_eq_getElem len] at fetch
  have boot := Nat.size_le_size (List.getElem?_eq_some_iff.mp fetch).choose.le
  have mag := signed_bound r.arrays r.clean o
  have rows := (ParityRows.magnitudeWidth_le.mpr r.input.resident.bounds.rows).trans mag
  have counts : (d.gate o).u.size + (d.gate o).v.size ≤ d.width := by
    cases o <;> simp only [Source.gate, Side.pick, Data.u, Data.v, Source.width] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold Source.scale
  · omega
  · omega
  · omega
  · omega
  · change (d.F+m).size ≤ _
    omega
  · change (Meter.limit d.c n).size ≤ _
    unfold Source.width
    omega
  · change d.c.h.size ≤ _
    unfold Source.width
    omega
  all_goals omega

#print axioms signed_bound
#print axioms Ready.sizes
end CVPRelease.DenseFeed
