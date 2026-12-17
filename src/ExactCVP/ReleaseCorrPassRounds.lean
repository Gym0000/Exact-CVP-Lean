import ExactCVP.ReleaseCorrPassFrame

/-! # Charging each real correction round at the displacement width

The loop's general-purpose rate adds two bits per remaining round. Here
the initial point and the fixed table are known. At round j we can instead
use the width of the j-th walk iterate. A gate still pays for the entire
cap, including the final check for exhaustion.
-/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State Memory bits run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open CorrBatch (Params)
open Correction (count Ready)
open CVP.FixedMoves (index walk walk_succ)
open CVP.ResidentPack (coeffWidth numeratorWidth)
open CVP.ResidentFuel (rateBound)

variable {m n g b A i k : ℕ} {d : Params m n} {x : Coeff n}
  {u : Memory} {e : ℕ} {P : Program} {s z : State}

/-- An explicit polynomial in dimensions and bit lengths. The only
growth in the coefficient budget is the displacement bit allowance A. -/
def wordWidth (m n g b A : ℕ) :=
  16*(A+1) + 3*(Correction.clearedBits m n g + (b+A) + 2)

def price (m n g b A : ℕ) := Correction.price (wordWidth m n g b A)

/-- The row count has a separate bit allowance because n can vanish. -/
structure Bounds (d : Params m n) (g b A : ℕ) : Prop where
  words : Correction.Words d.B d.t g
  moves : ∀ y ∈ d.us, ∀ j, bits (y j) ≤ b
  displacement : (2*d.cap+1).size ≤ A
  addr : d.addr ≤ A
  cells : (max d.cells d.limit).size ≤ A
  countBits : d.N.size ≤ A
  copyBits : d.v ≤ b

namespace Bounds

variable (h : Bounds d g b A)
include h

theorem capBits : d.cap.size ≤ A :=
  (Nat.size_le_size (by omega : d.cap ≤ 2*d.cap+1)).trans h.displacement

theorem iterate (hx : ∀ j, bits (x j) ≤ b) (hi : i ≤ d.cap) (j : Fin n) :
    bits (walk d.B d.t d.us x i j) ≤ b + (2*d.cap+1).size :=
  (CorrBatch.terminal_bits (cap := i) hx h.moves j).trans
    (Nat.add_le_add_left (Nat.size_le_size (by omega)) b)

theorem table (hx : ∀ j, bits (x j) ≤ b) (hi : i ≤ d.cap) :
    coeffWidth (walk d.B d.t d.us x i) d.us ≤ b+A :=
  Correction.coeff_le (fun j => (h.iterate hx hi j).trans (Nat.add_le_add_left h.displacement b))
    (fun y hy j => (h.moves y hy j).trans (Nat.le_add_right ..))

theorem gate (pos : e = d.callPC+8) (ready : d.ready x u) :
    CVPBase.Distance.Row.rate (CVP.ResidentFuel.width e d.base (count d.us) d.cap) ≤
      price m n g b A := by
  have small : (d.callPC+132).size ≤ A :=
    (Nat.size_le_size ((le_max_left ..).trans (le_max_left ..))).trans h.addr
  have pc := (Nat.size_le_size (by omega : e+120 ≤ d.callPC+132)).trans small
  have hi : d.cp+n ≤ d.cells := d.window_end
  have room := ready.room
  have cp := ready.high
  have last : (d.base+count d.us+8).size ≤ A :=
    (Nat.size_le_size ((show d.base+count d.us+8 ≤ d.cells by omega).trans
      (le_max_left ..))).trans h.cells
  have cap := h.capBits
  apply Correction.price_le
  unfold CVP.ResidentFuel.width wordWidth
  omega

/-- The rate of the round itself is independent of the remaining fuel.
Use the round part of the released rate estimate at zero extra growth.
The gate is bounded separately with the actual full counter. -/
theorem round (pos : e = d.callPC+8) (ready : d.ready x u)
    (coeff : coeffWidth x d.us ≤ b+A) :
    rateBound d.B d.t e d.l d.base d.cp d.up (count d.us) d.cap
      (numeratorWidth d.B d.t) (coeffWidth x d.us) ≤ price m n g b A := by
  apply max_le (h.gate pos ready)
  have rate := Correction.rate_le (cap := 0) ready h.words coeff h.addr pos.le
  exact (le_max_right _ _).trans rate

/-- The intermediate state contains the actual walk after i advances.
Each successive pass uses that point's own measured width. Early stops
and the seven-instruction exhaustion path end at the same PC. -/
theorem loop_path (pos : e = d.callPC+8) (hx : ∀ j, bits (x j) ≤ b)
    (left : ℕ) (le : i+left ≤ d.cap) (ready : d.ready (walk d.B d.t d.us x i) u)
    (fuel : u (d.base+count d.us+8) = ↑left) :
    ∃ w k, CVPBase.RAM.Path (Pilot.Relay.lower (Correction.image e)) (d.cp+n)
      (price m n g b A) e u (e+120) w k := by
  have place := Correction.placed (Correction.image_at e)
  induction left generalizing i u with
  | zero =>
    have low := ready.low
    have high := ready.high
    have room := ready.room
    obtain ⟨w, path, _⟩ := CVP.ResidentFuel.exhausted (N := count d.us) place.left.left
      (CVP.ResidentFuel.bounds e _ d.cap low) ready.input.source.header.table
      ready.input.source.header.length (Nat.succ_pos _) fuel
    exact ⟨w, 7, (path.widen (by omega)).mono_rate (h.gate pos ready)⟩
  | succ left ih =>
    let c := walk d.B d.t d.us x i
    obtain ⟨w, k, _, step, next, _, counter, _⟩ := CVP.ResidentFuel.pass d.B d.t c d.us
      place ready.input ready.room fuel (by omega : left+1 ≤ d.cap)
      (CVP.ResidentPack.matrix_bits d.B d.t) (CVP.ResidentPack.target_bits d.B d.t)
      (CVP.ResidentPack.coeff_bits c d.us c List.mem_cons_self)
      (fun y hy => CVP.ResidentPack.coeff_bits c d.us y (List.mem_cons_of_mem _ hy))
    have paid := step.mono_rate (h.round pos ready (h.table hx (by omega)))
    by_cases stop : index d.B d.t d.us c = 0
    · rw [ite_eq_left stop] at paid
      exact ⟨w, k, paid⟩
    · rw [ite_eq_right stop] at paid
      have after : d.ready (walk d.B d.t d.us x (i+1)) w := by
        rw [walk_succ]
        exact ⟨next, ready.room⟩
      obtain ⟨z, j, tail⟩ := ih (by omega) after counter
      exact ⟨z, k+j, paid.seq tail⟩

/-- The sharper path reaches the identical return in the arbitrary host.
An earlier return would contradict the resident PC interval. -/
theorem body_time (code : At P s.pc (Correction.code s.pc)) (live : s.halted = false)
    (pos : s.pc = d.callPC+8) (hx : ∀ j, bits (x j) ≤ b) (ready : d.ready x s.mem)
    (fuel : s.mem (d.base+count d.us+8) = ↑d.cap)
    (r : Correction.Returned P s d.B d.t x d.us d.l d.base d.cp d.up d.cap k z) :
    z.time ≤ s.time + k * price m n g b A := by
  obtain ⟨_, j, path⟩ := h.loop_path (i := 0) pos hx d.cap (by omega) ready fuel
  obtain ⟨w, law, pc, _, _, pay⟩ := Input.path_run_old path (s := s) rfl rfl live
  have tr := Correction.path_trace path (s := s) rfl rfl live
  have host := (tr.link code le_rfl).trans law
  rcases lt_trichotomy k j with early | eq | late
  · obtain ⟨v, op, prefixRun, _, fetch, nh, _⟩ := tr k early
    have same := Correction.pure_eq (r.law.symm.trans ((tr.link code early.le).trans prefixRun))
    have := (Correction.image_fetch fetch nh).2.1
    have := r.pc
    rw [same] at this
    omega
  · subst j
    exact (Correction.pure_eq (host.symm.trans r.law)) ▸ pay
  · have := (r.inside j late w (by rw [host]; simp)).2.1
    omega

end Bounds

#print axioms Bounds.iterate
#print axioms Bounds.round
#print axioms Bounds.loop_path
#print axioms Bounds.body_time

end CVPRelease.CorrPass
