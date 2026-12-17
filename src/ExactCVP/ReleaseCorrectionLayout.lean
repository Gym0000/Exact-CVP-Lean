import ExactCVP.ReleaseCorrectionAccess

/-! # Resident input, data extent and the exact terminal point -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory bits)
open CVPBase.Distance.Rows (Layout)
open CVP.FixedMoves (walk correct index advance)

variable {m n e base cp up cap a : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {mem : Memory}

/-- Number of rows actually scanned, including the first zero move. -/
def count (us : List (Fin n → ℤ)) : ℕ := (0::us).length

/-- One past all resident data and work cells. Matrix rows may have padding. -/
def extent (m n N : ℕ) (l : Layout) (cp up : ℕ) :=
  max (max (cp+n) (up+N*n)) (max (l.matrix + m*l.stride + n) (l.target+m))

/-- Only the actual resident inputs, the backup and enough space for
the counter. In particular there is no condition on the counter value. -/
structure Ready (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (c : Fin n → ℤ)
    (us : List (Fin n → ℤ)) (l : Layout) (base cp up : ℕ) (mem : Memory) : Prop where
  input : CVP.ResidentRound.Input B t c us l base cp up mem
  room : base + count us + 9 ≤ l.coeff

theorem Ready.low (h : Ready B t c us l base cp up mem) : 30 ≤ base :=
  h.input.source.header.low

theorem Ready.high (h : Ready B t c us l base cp up mem) : l.coeff + count us * n ≤ cp :=
  h.input.source.currentLow

theorem Ready.change (h : Ready B t c us l base cp up mem) {u : Memory}
    (keep : ∀ i, 18 ≤ i → i ≠ base+count us+8 → u i = mem i) :
    Ready B t c us l base cp up u := by
  have := h.low
  have := h.room
  refine ⟨h.input.congr (fun j hj hj' => keep j hj (by omega)) ?_
    (fun j hj => keep j (by omega) (by omega)), h.room⟩
  intro j hj
  exact keep (base+count us+j) (by omega) (by omega)

theorem Ready.tail (h : Ready B t c us l base cp up mem)
    (ha : extent m n (count us) l cp up ≤ a) (d : ℤ) :
    Ready B t c us l base cp up (mem.update a d) := by
  have lo := h.low
  have hi := h.high
  have room := h.room
  unfold extent at ha
  have same (i : ℕ) (lt : i < a) : mem.update a d i = mem i := by
    simp [Finsupp.update_apply, lt.ne]
  have x := h.input.source
  have hd := x.header
  refine ⟨⟨⟨⟨lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (same 24 (by omega)).trans x.pointAddr, (same 25 (by omega)).trans x.movesAddr,
    x.scoreRoom, x.matrixLow, x.targetLow, x.currentLow, x.movesLow, ?_, ?_, ?_, ?_⟩,
    h.input.room, ?_, h.input.separate⟩, room⟩
  · exact (same _ (by omega)).trans hd.rows
  · exact (same _ (by omega)).trans hd.cols
  · exact (same _ (by omega)).trans hd.matrix
  · exact (same _ (by omega)).trans hd.target
  · exact (same _ (by omega)).trans hd.coeff
  · exact (same _ (by omega)).trans hd.stride
  · exact (same _ (by omega)).trans hd.table
  · exact (same _ (by omega)).trans hd.length
  · intro i j
    have := Nat.mul_le_mul_right l.stride i.isLt.le
    exact (same _ (by omega)).trans (x.matrix i j)
  · intro i
    exact (same _ (by omega)).trans (x.target i)
  · intro j
    exact (same _ (by omega)).trans (x.current j)
  · intro i u hu j
    have hi' : i+1 ≤ count us := (List.getElem?_eq_some_iff.mp hu).choose
    have bound := Nat.mul_le_mul_right n hi'
    rw [Nat.succ_mul] at bound
    exact (same _ (by omega)).trans (x.moves i u hu j)
  · intro j hj
    exact (same (base+count us+j) (by omega)).trans ((h.input.descriptor j hj).trans
      (same (18+j) (by omega)).symm)

/-- Even the unaccepted last improvement is present at the point address. -/
theorem terminal {P : CVPMachine.RAM.Program}
    (place : CVPMachine.Algorithm.Structured.At P e (CVP.ResidentFuel.code e))
    (h : Ready B t c us l base cp up mem) (fuel : mem (base+count us+8) = ↑cap) :
    ∃ r k w, CVPBase.RAM.Path P (cp+n) w e mem (e+120) r k ∧
      CVP.ResidentRound.point n cp r = walk B t us c cap := by
  have low := h.low
  have high := h.high
  have room := h.room
  induction cap generalizing c mem with
  | zero =>
    obtain ⟨r, path, _⟩ := CVP.ResidentFuel.exhausted (N := count us) place.left.left
      (CVP.ResidentFuel.bounds e _ 0 low) h.input.source.header.table
      h.input.source.header.length (Nat.succ_pos _) fuel
    exact ⟨r, _, _, path.widen (by omega), funext fun j =>
      (path.frame (show 8 ≤ cp+j.val by omega)).trans (h.input.source.current j)⟩
  | succ k ih =>
    obtain ⟨r, j, _, run, next, _, left, _⟩ :=
      CVP.ResidentFuel.pass B t c us place h.input room fuel le_rfl
        (CVP.ResidentPack.matrix_bits B t) (CVP.ResidentPack.target_bits B t)
        (CVP.ResidentPack.coeff_bits c us c List.mem_cons_self)
        (fun u hu => CVP.ResidentPack.coeff_bits c us u (List.mem_cons_of_mem _ hu))
    by_cases stop : index B t us c = 0
    · rw [ite_eq_left stop] at run
      have fixed := (CVP.FixedMoves.stationary_iff B t us c).mpr stop
      refine ⟨r, j, _, run, ?_⟩
      rw [walk, Function.iterate_fixed fixed]
      exact (funext next.source.current).trans fixed
    · rw [ite_eq_right stop] at run
      obtain ⟨z, p, w, more, eq⟩ := ih ⟨next, room⟩ left
      exact ⟨z, j+p, _, (run.mono_rate (le_max_left _ w)).seq (more.mono_rate (le_max_right ..)), eq⟩

end CVPRelease.Correction
#print axioms CVPRelease.Correction.terminal
