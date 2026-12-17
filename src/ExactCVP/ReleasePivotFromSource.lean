import ExactCVP.ReleasePivotScanStep

/-!
# Charged reverse scan followed by resident completion

The combined program starts with the original order and returns the
active matrix. Its interpretation on all suffix coordinates is `pivot`.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
  (Layout Ports writes magnitude entryMagnitude requiredWidth stepBound)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored addr)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.FlagBasis GS

variable {w : Window} {n p : ℕ} {z : Fin n → ℤ} {l : Layout w (active z)}
    {m : LinftySVP.Algorithm.Memory}

namespace Scan

theorem loop_run (h : Cursor l p n m)
    (wide : 2 * (magnitude z).size ≤ (w.env 0).width) :
    Runs w loop m (n * (11+3) + 3) (area l.vec (active z)) (Cursor l p 0) := by
  apply Runs.countdown (r := 54) (I := Cursor l p) (bank_room l)
    (by simp [area]) h.loaded.room h (fun _ _ c => c.counter) (fun _ _ c => c.stable)
  intro j s hj c
  let i : Fin n := ⟨j,hj⟩
  have hw : LinftySVP.Algorithm.bits (z i) ≤ (magnitude z).size :=
    Nat.size_le_size (entryMagnitude z i)
  have sq := LinftySVP.Random.bits_mul_le (z i) (z i)
  exact body_run i c (by omega) (sq.trans (by omega))

/-- The reverse scan uses only the vector destination and registers.
At return, registers 50–52 are precisely the C5 ports. -/
theorem run (h : Loaded l p m) (wide : 2 * (magnitude z).size ≤ (w.env 0).width) :
    Runs w code m (14*n+8) (area l.vec (active z) ∪ {50}) (Ports l (input z)) := by
  have before := (setup_run h).seq_same (fun _ _ c => loop_run c wide)
  have path := before.seq (fun _ _ c => finish_run c)
  rwa [show 14*n+8 = 3 + (n*(11+3)+3) + 2 by omega]

/-- Register and buffer footprint of the complete returning program. -/
def footprint (q b a : ℕ) : Finset ℕ := area q a ∪ {50} ∪ writes b a

theorem Loaded.preserved {u : LinftySVP.Algorithm.Memory} (h : Loaded l p m)
    (same : SameOutside (footprint l.vec l.mat (active z)) m u) :
    u 53 = p ∧ ∀ i : Fin n, u (p+i.val) = z i := by
  have := h.above
  have := h.sep
  have := l.separate
  refine ⟨(same 53 (by simp [footprint,area,writes,show ctl = 256 from rfl]; omega)).trans h.ptr,?_⟩
  intro i
  exact (same _ (by simp [footprint,area,writes,show ctl = 256 from rfl]; omega)).trans (h.entry i)

/-- No geometry is needed to run the machine or read back its matrix. -/
theorem program_run (h : Loaded l p m)
    (wide : requiredWidth (active z) (magnitude z) ≤ (w.env 0).width) :
    Runs w program m (14*n+8 + stepBound (active z) (magnitude z).size)
      (footprint l.vec l.mat (active z)) (fun u =>
        (u 53 = p ∧ ∀ i : Fin n, u (p+i.val) = z i) ∧
        Ports l (input z) u ∧ Stored u l.mat (C5.completion (input z))) := by
  have sq : 2 * (magnitude z).size ≤ (w.env 0).width := by
    unfold requiredWidth at wide
    omega
  have cost : requiredWidth (active z) (magnitude (input z)) ≤ (w.env 0).width := by
    rwa [magnitude_input]
  have path := (run h sq).seq (fun _ _ ports => completion_runs l (input z) ports cost)
  rw [magnitude_input] at path
  exact path.result fun _ fr post => ⟨h.preserved fr,post⟩

end Scan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (Fin n → ℝ) →ₗ[ℝ] E) (S : Submodule ℝ E) {R : ℝ}

/-- One fixed text from a read-only source in actual suffix order. This
charges both the reverse scan and `HKZBlock.machine`. Even the degenerate
zero and empty cases use the same code and need no initialized work cells. -/
theorem machine_from_source (h : Scan.Loaded l p m)
    (wide : requiredWidth (active z) (magnitude z) ≤ (w.env 0).width)
    (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R) :
    Runs w Scan.program m (14*n+8 + stepBound (active z) (magnitude z).size)
      (Scan.footprint l.vec l.mat (active z)) (fun u =>
        (u 53 = p ∧ ∀ i : Fin n, u (p+i.val) = z i) ∧
        Ports l (input z) u ∧ Stored u l.mat (C5.completion (input z)) ∧
        (∀ i j : Fin (active z),
          u (addr l.mat (active z) (oldOrder i).val (newOrder j).val) =
            pivot z (Fin.castLE (active_le z) i) (Fin.castLE (active_le z) j)) ∧
        IsUnit (pivot z).det ∧ ∀ i, ‖gs S (column (transform f (pivot z))) i‖ ≤ R) := by
  have sq : 2 * (magnitude z).size ≤ (w.env 0).width := by
    unfold requiredWidth at wide
    omega
  have cost : requiredWidth (active z) (magnitude (input z)) ≤ (w.env 0).width := by
    rwa [magnitude_input]
  have path := (Scan.run h sq).seq (fun _ _ ports => machine f S z short hold l ports cost)
  rw [magnitude_input] at path
  exact path.result fun _ fr post => ⟨h.preserved fr,post⟩

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- The combined program in caller text with time bounded in terms of
the original suffix and its actual input encoding. -/
theorem placed_from_source (h : Scan.Loaded l p m)
    (wide : requiredWidth n (magnitude z) ≤ (w.env 0).width)
    (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (hm : s.mem = m) (live : s.halted = false)
    (place : At P s.pc (fragment ctl (lowered Scan.program) s.pc))
    (L : ℕ) (room : s.pc + (lowered Scan.program).size ≤ L) :
    ∃ y : LinftySVP.Algorithm.State, ∃ k,
      y.pc = s.pc + (lowered Scan.program).size ∧ y.halted = false ∧
      Span w L P s y k ∧ k ≤ 14*n+8 + C5.arithmeticFee (C5.zwidth z) ∧
      y.time ≤ s.time + w.unit L * (14*n+8 + C5.arithmeticFee (C5.zwidth z)) ∧
      WritePrefix P s k (Scan.footprint l.vec l.mat (active z)) ∧
      SameOutside (Scan.footprint l.vec l.mat (active z)) s.mem y.mem ∧
      (y.mem 53 = p ∧ ∀ i : Fin n, y.mem (p+i.val) = z i) ∧
      Ports l (input z) y.mem ∧ Stored y.mem l.mat (C5.completion (input z)) := by
  have hw := width_input_le z
  have fee := stepBound_input_le z
  rw [magnitude_input] at hw fee
  obtain ⟨u,k,path,cost,post,fr,pre⟩ := Scan.program_run h (hw.trans wide)
  obtain ⟨y,mem,pc,running,charge⟩ := path s hm
  have sp := charge P live place L room
  have price := cost.trans (Nat.add_le_add_left fee (14*n+8))
  refine ⟨y,k,pc,running live,sp,price,
    sp.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _),
    pre P s hm live place,?_,?_⟩
  · rwa [hm,mem]
  · rwa [mem]

#print axioms Scan.program
#print axioms Scan.run
#print axioms Scan.program_run
#print axioms machine_from_source
#print axioms placed_from_source

end CVPRelease.Pivot
