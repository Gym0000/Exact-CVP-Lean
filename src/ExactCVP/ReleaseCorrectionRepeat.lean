import ExactCVP.ReleaseCorrectionPacked

/-! # Calling the same public interface again without resetting state -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run space)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Text lowered ctl Window)
open LinftySVP.Layered.Main.Impl.Kit (Span)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_append writePrefix_mono)
open CVPBase.Distance.Rows (Layout)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)

variable {m n base cp up cap k : ℕ} {l : Layout} {s z : State} {P : Program}
    {B : Matrix (Fin m) (Fin n) ℚ} {t t' : Fin m → ℚ} {c c' : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

/-- Equality of the resident fields that a point/target writer must supply.
Changing the target can change the common denominator, hence the matrix
cells must also be correct for the new target. The old counter is irrelevant. -/
structure Replaced (B : Matrix (Fin m) (Fin n) ℚ) (t' : Fin m → ℚ) (c' : Fin n → ℤ)
    (us : List (Fin n → ℤ)) (l : Layout) (base cp up : ℕ) (old u : Memory) : Prop where
  registers : ∀ i, 18 ≤ i → i < 28 → u i = old i
  backup : ∀ j ≤ 7, u (base+count us+j) = old (base+count us+j)
  matrix : ∀ i j, u (l.matrix+i.val*l.stride+j.val) =
    CVPBase.Distance.clear (CVPBase.Distance.denominator B t') (B i j)
  target : ∀ i, u (l.target+i.val) =
    CVPBase.Distance.clear (CVPBase.Distance.denominator B t') (t' i)
  current : ∀ i, u (cp+i.val) = c' i
  moves : ∀ i < count us, ∀ j : Fin n, u (up+i*n+j.val) = old (up+i*n+j.val)

theorem Ready.replace {old u : Memory} (h : Ready B t c us l base cp up old)
    (data : Replaced B t' c' us l base cp up old u) :
    Ready B t' c' us l base cp up u := by
  have x := h.input.source
  have r := data.registers
  have head : CVPBase.Selection.Batch.Header u l m n base (count us) := by
    refine ⟨h.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [r _ (by decide) (by decide)]
    all_goals first | exact x.header.rows | exact x.header.cols | exact x.header.matrix
                    | exact x.header.target | exact x.header.coeff | exact x.header.stride
                    | exact x.header.table | exact x.header.length
  refine ⟨⟨⟨head, (r _ (by decide) (by decide)).trans x.pointAddr,
    (r _ (by decide) (by decide)).trans x.movesAddr, x.scoreRoom, x.matrixLow, x.targetLow,
    x.currentLow, x.movesLow, data.matrix, data.target, data.current, ?_⟩,
    h.input.room, ?_, h.input.separate⟩, h.room⟩
  · exact fun i y get j => (data.moves i (List.getElem?_eq_some_iff.mp get).choose j).trans
      (x.moves i y get j)
  · exact fun j hj => (data.backup j hj).trans ((h.input.descriptor j hj).trans
      (r _ (by omega) (by omega)).symm)

/-- A second call with the previous point, including after failure. -/
theorem Called.again (r : Called P s B t c us l base cp up cap k z)
    (room : base+count us+9 < l.coeff) (place : At P z.pc (caller z.pc)) :
    ∃ j y, Called P z B t (walk B t us c cap) us l base cp up cap j y ∧
      run P (k+j) s = PMF.pure y ∧ WritePrefix P s (k+j) (Finset.range (cp+n)) ∧
      y.pc = s.pc+264 ∧ y.mem 28 = ↑cap := by
  obtain ⟨j, y, second⟩ := caller_run place r.live (r.next room.le) room r.permanent
  exact ⟨j, y, second, (r.resume _).trans second.law,
    writePrefix_append r.law r.writes second.writes, by rw [second.pc, r.pc], second.permanent⟩

/-- Composition with an arbitrary certified point and target writer. The
middle block can freely use the old counter and spill. Its writes and cost
are included in the joint law. Register 28 alone supplies the new budget. -/
theorem Called.then_call {w : Window} {text : Text} {ticks : ℕ} {E : Finset ℕ}
    (r : Called P s B t c us l base cp up cap k z)
    (room : base+count us+9 < l.coeff)
    (place : At P z.pc (fragment ctl (lowered text) z.pc))
    (writer : Runs w text z.mem ticks E (Replaced B t' c' us l base cp up z.mem))
    (protect : 28 ∉ E)
    (second : At P (z.pc+(lowered text).size) (caller (z.pc+(lowered text).size))) :
    ∃ j v d y, j ≤ ticks ∧
      Span w (z.pc+(lowered text).size) P z v j ∧ PrefixIn text z.mem j E ∧
      SameOutside E z.mem v.mem ∧ Ready B t' c' us l base cp up v.mem ∧
      Called P v B t' c' us l base cp up cap d y ∧
      run P (k+j+d) s = PMF.pure y ∧
      WritePrefix P s (k+j+d) (Finset.range (cp+n) ∪ E) ∧
      SameOutside (Finset.range (cp+n) ∪ E) s.mem y.mem ∧
      y.pc = z.pc+(lowered text).size+132 ∧ y.halted = false ∧ y.mem 28 = ↑cap ∧
      result n cp y.mem = (correct B t' us cap c').1 ∧
      y.peak ≤ max s.peak (space s.mem) + 2*(y.time-s.time) := by
  obtain ⟨u, j, steps, len, value, fr, pre⟩ := writer
  obtain ⟨v, data, pc, live, hosts⟩ := steps z rfl
  have span := hosts P r.live place _ le_rfl
  rw [← data] at fr value
  have ready := (r.next room.le).replace value
  have reg := (fr 28 protect).trans r.permanent
  rw [← pc] at second
  obtain ⟨d, y, call⟩ := caller_run second (live r.live) ready room reg
  have first := (r.resume j).trans span.run
  have law := (Input.continue_run first d).trans call.law
  have writes : WritePrefix P s (k+j+d) (Finset.range (cp+n) ∪ E) :=
    writePrefix_append first (writePrefix_append r.law
      (writePrefix_mono r.writes Finset.subset_union_left)
      (writePrefix_mono (pre P z rfl r.live place) Finset.subset_union_right))
      (writePrefix_mono call.writes Finset.subset_union_left)
  refine ⟨j, v, d, y, len, span, pre, fr, ready, call, law, writes,
    writes.frame _ le_rfl y (by rw [law]; simp), by rw [call.pc, pc], call.live,
    call.permanent, call.result_eq.1, ?_⟩
  have rest : run P (j+d) z = PMF.pure y := (Input.continue_run span.run d).trans call.law
  have supp : y ∈ (run P (j+d) z).support := by rw [rest]; simp
  have pay := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P _ z y r.well supp
  have mono := (FasterSVP.RAM.run_mono P _ z y supp).1
  have init := (FasterSVP.RAM.run_mono P k s z (by rw [r.law]; simp : z ∈ (run P k s).support)).1
  have := r.peak
  omega

end CVPRelease.Correction
#print axioms CVPRelease.Correction.Called.again
#print axioms CVPRelease.Correction.Called.then_call
