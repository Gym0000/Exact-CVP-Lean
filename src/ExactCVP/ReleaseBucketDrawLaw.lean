import ExactCVP.ReleaseBucketDrawRead
import ExactCVP.ReleaseBucketDrawAccess

/-! # Joint draw, charged exit and continuation -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s y z : LinftySVP.Algorithm.State} {u n Q b p : ℕ}
  {ret : Tape (len u n) → LinftySVP.Algorithm.State}

/-- Complete observable result at a live return. In particular the random
fields agree with the pilot for any way of supplying its other fields. -/
structure Returned (s : LinftySVP.Algorithm.State) (u n Q b p : ℕ) (φ : Sample u n)
    (y : LinftySVP.Algorithm.State) : Prop where
  pc : y.pc = s.pc + 50
  live : y.halted = false
  inputs : Entry y.mem u n Q b p
  desc : Desc y.mem u n Q p
  frame : SameOutside (writes u n p) s.mem y.mem
  high : ∀ a, 256 < a → (a < p ∨ xp u n p ≤ a) → y.mem a = s.mem a
  tape : Resident y.mem p (encode φ)
  flat : read u n p y = φ
  viaPointers : readDesc u n y = φ
  pilot : ∀ (xs : List (Spec.Coeff n)) (q : List Bool),
    Pilot.B.Tagged y.mem p (Pilot.B.flat (BucketOrder.input φ xs q).a) ∧
    Pilot.B.Tagged y.mem (ep u n p) (List.ofFn (BucketOrder.input φ xs q).e)

/-- The inputs may have arbitrary lengths and signs. The disjointness
condition here concerns only the specific table whose preservation is used. -/
theorem Returned.signed {φ : Sample u n} (a : Returned s u n Q b p φ y)
    {xs : List (Spec.Coeff n)} (hb : 256 < b) (sep : apart b (xs.length*n) p (len u n))
    (rows : RowsAt s.mem b xs) : RowsAt y.mem b xs :=
  rows_frame a.frame hb sep rows

theorem Physical.returned {w : Window} (path : Physical w P s u n Q p z ret)
    (high : 257 < p) (e : Entry s.mem u n Q b p) (φ : Sample u n) :
    Returned s u n Q b p φ (ret (encode φ)) := by
  have fr := path.call.frame (tapeLaw_mem (encode φ))
  have res := path.resident (encode φ)
  exact ⟨path.call.pc _, path.call.live _, entry_frame high fr e, path.desc _, fr,
    high_frame fr, res, path.read_sample φ, path.read_desc φ, tagged res⟩

/-- The exit distribution can be constructed directly by observing the RAM.
The entire state remains joint with the sample, including time and peak. -/
noncomputable def observed (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (u n : ℕ) :
    PMF (Flow.Exit (Sample u n)) :=
  (run P (ticks u n) s).map (fun y => ⟨readDesc u n y, y, ticks u n⟩)

theorem Physical.observed_eq {w : Window} (path : Physical w P s u n Q p z ret) :
    observed P s u n = exits (Truncate.uniform (Sample u n)) (ret ∘ encode) (ticks u n) := by
  rw [observed, path.sample_call.law, PMF.map_comp, exits]
  apply congrArg (PMF.map · (Truncate.uniform (Sample u n)))
  funext φ
  simp only [Function.comp_apply, path.read_desc]

theorem uniform_product (u n : ℕ) :
    Truncate.uniform (Sample u n) =
      independent (Truncate.uniform (CVP.BinaryFiber.Maps (k u) n))
        (Truncate.uniform (Fin (k u) → CVP.BinaryFiber.Bit)) := by
  have split := Pilot.B.drawUniform_split (Equiv.refl (Sample u n)) (id : Sample u n → Sample u n)
  rw [PMF.map_id] at split
  exact split

/-- Every supported return, with no choice of representative, has all the
specified physical fields. The same holds for its own decoded draw. -/
theorem support_return (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    (hy : y ∈ (run P (ticks u n) s).support) : Returned s u n Q b p (readDesc u n y) y := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  rw [path.sample_call.law] at hy
  obtain ⟨φ, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  simp only [Function.comp_apply, path.read_desc]
  exact path.returned high e φ

/-- A direct draw-indexed interface with exact duration, physical joint
law, per-return readback and a continuation in the same caller. -/
theorem draw_segment (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    ∃ f : Sample u n → LinftySVP.Algorithm.State,
      Call (win u n Q p high) P s (ticks u n) 50 (writes u n p)
        (Truncate.uniform (Sample u n)) f ∧
      Flow.Segment P s (ticks u n) (exits (Truncate.uniform (Sample u n)) f (ticks u n)) ∧
      observed P s u n = exits (Truncate.uniform (Sample u n)) f (ticks u n) ∧
      (∀ φ, Returned s u n Q b p φ (f φ)) ∧
      ∀ extra, run P (ticks u n + extra) s =
        (Truncate.uniform (Sample u n)).bind fun φ => run P extra (f φ) := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  exact ⟨_, path.sample_call, path.sample_call.segment, path.observed_eq,
    path.returned high e, path.sample_call.resume⟩

/-- The matrix and offset are independent even when observed via two
separate physical pointers. -/
theorem matrix_offset (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    (run P (ticks u n) s).map (readDesc u n) =
      independent (Truncate.uniform (CVP.BinaryFiber.Maps (k u) n))
        (Truncate.uniform (Fin (k u) → CVP.BinaryFiber.Bit)) := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  exact path.descriptor_marginal.trans (uniform_product u n)

#print axioms Returned.signed
#print axioms Physical.returned
#print axioms Physical.observed_eq
#print axioms support_return
#print axioms draw_segment
#print axioms matrix_offset

end CVPRelease.BucketDraw
