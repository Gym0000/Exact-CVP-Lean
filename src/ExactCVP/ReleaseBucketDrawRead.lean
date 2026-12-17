import ExactCVP.ReleaseBucketDrawRun

/-! # The matrix-first tape, physical readback and pilot tags -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

abbrev Sample (u n : ℕ) := CVP.Recombination.Draw (k u) n

/-- Total decoder for a matrix-first buffer at a known address. -/
def read (u n p : ℕ) (s : LinftySVP.Algorithm.State) : Sample u n :=
  Truncate.readDraw (Draw.observe p (len u n) s)

/-- The same two fields read independently through the final descriptors. -/
def readDesc (u n : ℕ) (s : LinftySVP.Algorithm.State) : Sample u n :=
  (Matrix.of.toFun fun i a => Truncate.fieldBit
    (decide (s.mem ((s.mem 207).toNat + (Truncate.rowSlot i a).val) = 2)),
   fun i => Truncate.fieldBit (decide (s.mem ((s.mem 206).toNat + i.val) = 2)))

variable {u n Q p : ℕ} {m : LinftySVP.Algorithm.Memory} {s : LinftySVP.Algorithm.State}

def encode (φ : Sample u n) : Tape (len u n) := fun i => Truncate.writeDraw φ i.val

theorem decode_encode (φ : Sample u n) : Truncate.readDraw (encode φ) = φ :=
  (Truncate.drawEquiv (k u) n).apply_symm_apply φ

theorem encode_decode (t : Tape (len u n)) :
    encode (u := u) (n := n) (Truncate.readDraw t) = t :=
  (Truncate.drawEquiv (k u) n).symm_apply_apply t

theorem encoded_law (u n : ℕ) :
    (Truncate.uniform (Sample u n)).map encode = tapeLaw (len u n) :=
  Truncate.uniform_map_equiv (Truncate.drawEquiv (k u) n).symm

theorem decoded_law (u n : ℕ) :
    (tapeLaw (len u n)).map (Truncate.readDraw (k := k u) (n := n)) =
      Truncate.uniform (Sample u n) :=
  Truncate.readDraw_uniform _ _

theorem read_eq {t : Tape (len u n)} (res : Resident s.mem p t) :
    read u n p s = Truncate.readDraw t := by
  have same : Draw.observe p (len u n) s = t :=
    Pilot.B.drawRead_tagged (Pilot.B.drawTagged_ofFn.mpr res)
  rw [read, same]

theorem readDesc_eq (d : Desc s.mem u n Q p) : readDesc u n s = read u n p s := by
  obtain ⟨_, _, _, _, _, off, mat, _⟩ := d
  apply Prod.ext
  · apply Matrix.ext
    intro i a
    change Truncate.fieldBit (decide (s.mem ((s.mem 207).toNat +
      (Truncate.rowSlot i a).val) = 2)) = Truncate.fieldBit
        (decide (s.mem (p + (Truncate.rowSlot i a).val) = 2))
    rw [mat, Int.toNat_natCast]
  · funext i
    change Truncate.fieldBit (decide (s.mem ((s.mem 206).toNat + i.val) = 2)) =
      Truncate.fieldBit (decide (s.mem (p + (k u * n + i.val)) = 2))
    rw [off, Int.toNat_natCast, ep, Nat.add_assoc]

theorem digit (x : Bool) : decide ((Truncate.fieldBit x).val = 1) = x := by
  cases x <;> rfl

/-- The agreement is for arbitrary coefficient lists and quota encodings.
The row data and the quota have no role in interpreting either random field. -/
theorem tagged_readDraw {t : Tape (len u n)} (res : Resident m p t)
    (xs : List (Spec.Coeff n)) (q : List Bool) :
    let I := BucketOrder.input (Truncate.readDraw (k := k u) t) xs q
    Pilot.B.Tagged m p (Pilot.B.flat I.a) ∧
    Pilot.B.Tagged m (ep u n p) (List.ofFn I.e) := by
  intro I
  constructor
  · rw [← Pilot.B.drawRows_flat, Pilot.B.drawTagged_ofFn]
    intro x
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
    rw [Pilot.B.drawRows_cell]
    change m (p + (Truncate.rowSlot i a).val) =
      Pilot.B.tag (decide ((Truncate.fieldBit
        (t (Fin.castAdd (k u) (Truncate.rowSlot i a)))).val = 1))
    rw [digit]
    exact res (Fin.castAdd (k u) (Truncate.rowSlot i a))
  · rw [Pilot.B.drawTagged_ofFn]
    intro i
    change m (p + k u * n + i.val) =
      Pilot.B.tag (decide ((Truncate.fieldBit (t (Fin.natAdd (k u * n) i))).val = 1))
    rw [Nat.add_assoc, digit]
    exact res (Fin.natAdd (k u * n) i)

theorem tagged {φ : Sample u n} (res : Resident m p (encode φ))
    (xs : List (Spec.Coeff n)) (q : List Bool) :
    Pilot.B.Tagged m p (Pilot.B.flat (BucketOrder.input φ xs q).a) ∧
    Pilot.B.Tagged m (ep u n p) (List.ofFn (BucketOrder.input φ xs q).e) := by
  have both := tagged_readDraw (u := u) res xs q
  rw [decode_encode] at both
  exact both

variable {w : Window} {P : LinftySVP.Algorithm.Program} {z : LinftySVP.Algorithm.State}
    {ret : Tape (len u n) → LinftySVP.Algorithm.State}

namespace Physical

variable (path : Physical w P s u n Q p z ret)

include path

theorem sample_call :
    Call w P s (ticks u n) 50 (writes u n p) (Truncate.uniform (Sample u n))
      (ret ∘ encode) := by
  refine ⟨?_, fun φ => path.call.pc (encode φ), fun φ => path.call.live (encode φ),
    fun φ => path.call.time (encode φ), path.call.bounds, path.call.writes⟩
  rw [path.call.law, ← encoded_law, PMF.map_comp]

theorem read_sample (φ : Sample u n) : read u n p (ret (encode φ)) = φ :=
  (read_eq (path.resident (encode φ))).trans (decode_encode φ)

theorem read_desc (φ : Sample u n) : readDesc u n (ret (encode φ)) = φ :=
  (readDesc_eq (path.desc (encode φ))).trans (path.read_sample φ)

theorem marginal :
    (run P (ticks u n) s).map (read u n p) = Truncate.uniform (Sample u n) :=
  path.sample_call.observe _ path.read_sample

theorem descriptor_marginal :
    (run P (ticks u n) s).map (readDesc u n) = Truncate.uniform (Sample u n) :=
  path.sample_call.observe _ path.read_desc

theorem tape_marginal :
    (run P (ticks u n) s).map (Draw.observe p (len u n)) = Draw.fairBits (len u n) := by
  rw [← tapeLaw_fair]
  apply path.call.observe
  intro t
  exact Pilot.B.drawRead_tagged (Pilot.B.drawTagged_ofFn.mpr (path.resident t))

open scoped ENNReal in
theorem probability (φ : Sample u n) :
    (run P (ticks u n) s).map (read u n p) φ = ((2 : ℝ≥0∞)^len u n)⁻¹ := by
  rw [path.marginal, Truncate.uniform_apply, Truncate.draw_card, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- Observation commutes with the full state law, so every continuation
receives the very state containing its draw. -/
theorem joint :
    (run P (ticks u n) s).map (fun y => (readDesc u n y, y)) =
      (Truncate.uniform (Sample u n)).map (fun φ => (φ, ret (encode φ))) := by
  rw [path.sample_call.law, PMF.map_comp]
  apply congrArg (PMF.map · (Truncate.uniform (Sample u n)))
  funext φ
  simp only [Function.comp_apply, path.read_desc]

end Physical

#print axioms read
#print axioms readDesc
#print axioms encode
#print axioms tagged
#print axioms Physical.sample_call
#print axioms Physical.marginal
#print axioms Physical.joint
#print axioms Physical.probability

end CVPRelease.BucketDraw

