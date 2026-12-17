import ExactCVP.ReleaseNetTapeBits

/-!
# One flat tape and one optional rectangular request

The two padded bin words come first, then the modulus offset, the full
one-attempt residue budget and finally the sign and magnitude word.
All offsets in this layout depend only on the public dimensions and height.
-/

namespace CVPRelease.NetTape

open GDD.External

def binBits (H : ℕ) : ℕ := Nat.clog 2 (H + 1)

/-- Total host randomness for one draw. The reply kernel has its own law. -/
def length (n H : ℕ) : ℕ :=
  binBits H + (binBits H + ((H + 16) + (Residue.budget n H 1 + (H + 1))))

abbrev Tape (n H : ℕ) := Bits (length n H)

abbrev Bin (H : ℕ) := Fin (Range.binCount H)

abbrev Blocks (n H : ℕ) :=
  Bin H × Bin H × Bits (H + 16) × Bits (Residue.budget n H 1) × Bits (H + 1)

theorem length_eq (n H : ℕ) :
    length n H = 2 * Nat.clog 2 (H + 1) + (H + 16) + n * (H + 17) + (H + 1) := by
  unfold length binBits Residue.budget
  omega

/-- Decode the two whole bin words and keep the remaining blocks at full width. -/
def unpack (n H : ℕ) (x : Tape n H) : Blocks n H :=
  let a := split (binBits H) (binBits H + ((H + 16) + (Residue.budget n H 1 + (H + 1)))) x
  let b := split (binBits H) ((H + 16) + (Residue.budget n H 1 + (H + 1))) a.2
  let c := split (H + 16) (Residue.budget n H 1 + (H + 1)) b.2
  (word a.1, word b.1, c.1, split (Residue.budget n H 1) (H + 1) c.2)

/-- No two blocks share randomness. Every assignment has exactly one flat encoding. -/
theorem unpack_bijective (n H : ℕ) : Function.Bijective (unpack n H) := by
  let e : Bits (binBits H) ≃ Bin H := Equiv.ofBijective word (word_bijective _)
  let tail := (Fin.appendEquiv (α := Bool) (Residue.budget n H 1) (H + 1)).symm
  let rest := (Fin.appendEquiv (α := Bool) (H + 16) _).symm.trans
    ((Equiv.refl _).prodCongr tail)
  let second := (Fin.appendEquiv (α := Bool) (binBits H) _).symm.trans (e.prodCongr rest)
  exact ((Fin.appendEquiv (α := Bool) (binBits H) _).symm.trans (e.prodCongr second)).bijective

variable {m n p H : ℕ}

/-- Everything retained when a query is actually sent. -/
structure Call (m n : ℕ) where
  query : Spec.Basis m n
  change : Forced.IntMatrix n
  multiplier : ℤ

/-- A bad bin gives the padding atom. A rejected pivot or rank zero gives
a valid bin's zero coefficient. Only `ask` needs an external result. -/
inductive Plan (m n : ℕ) where
  | padding
  | rejected
  | ask (call : Call m n)

/-- Decode using the exact change of basis and the preselected signed integer. -/
def Call.decode (c : Call m n) (reply : Spec.Coeff n) : Spec.Coeff n :=
  Forced.scale c.multiplier (Forced.computeDecode c.change reply)

/-- The only data sent to the service. -/
def Plan.query? : Plan m n → Option (Spec.Basis m n)
  | .padding => none
  | .rejected => none
  | .ask c => some c.query

/-- Total deterministic completion. Both local failures and a missing
service answer use the zero vector. -/
def Plan.finish (plan : Plan m n) (reply : Option (Spec.Coeff n)) : Spec.Coeff n :=
  match plan with
  | .padding => fun _ => 0
  | .rejected => fun _ => 0
  | .ask c => (reply.map c.decode).getD (fun _ => 0)

/-- Interpret a prepared request using a result container supplied by the caller.
The service is used only in the query branch, with a deterministic reply decoder. -/
def Plan.run {R : Type*} (plan : Plan m n) (pureResult : Spec.Coeff n → R)
    (mapResult : (Spec.Coeff n → Spec.Coeff n) → R → R)
    (service : Spec.Basis m n → R) : R :=
  match plan.query? with
  | none => pureResult (plan.finish none)
  | some Q => mapResult (fun v => plan.finish (some v)) (service Q)

variable (A : Spec.Basis m n)

/-- The modulus may be composite. The rectangular builder tests the pivot. -/
def request (z : GFH.Residues n p) (a : ℤ) : Plan m n :=
  match Rect.prepare A z with
  | none => .rejected
  | some (D, Q) => .ask ⟨Q, D, a⟩

/-- The only residue draw is one whole-word attempt. Even on exhaustion
its zero residue goes through the same request builder. -/
def forModulus (H j p : ℕ) (r : Bits (Residue.budget n H 1)) (s : Bits (H + 1)) :
    Plan m n :=
  request A (Residue.paddedDraw n p H 1 r) (Range.signedCandidate j (signed j s))

/-- Padding is decided before reading any of the three later blocks. -/
def atBins (H : ℕ) (u v : Bin H) (t : Bits (H + 16)) (r : Bits (Residue.budget n H 1))
    (s : Bits (H + 1)) : Plan m n :=
  if u.val ≤ H ∧ v.val ≤ H then
    let i := u.val + 16
    forModulus A H v.val (Range.candidate i (offset i t)) r s
  else .padding

/-- Complete pure host program up to the single optional service call. -/
def prepare (H : ℕ) (x : Tape n H) : Plan m n :=
  let b := unpack n H x
  atBins A H b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2

/-- Run the host on one flat tape with only a single service argument. -/
def program {R : Type*} (H : ℕ) (x : Tape n H) (pureResult : Spec.Coeff n → R)
    (mapResult : (Spec.Coeff n → Spec.Coeff n) → R → R)
    (service : Spec.Basis m n → R) : R :=
  (prepare A H x).run pureResult mapResult service

theorem prepare_blocks (x : Tape n H) {u v : Bin H} {t r s}
    (h : unpack n H x = (u, v, t, r, s)) :
    prepare A H x = atBins A H u v t r s := by
  rw [prepare, h]

theorem request_ask_iff {z : GFH.Residues n p} {a : ℤ} {c : Call m n} :
    request A z a = .ask c ↔
      Rect.prepare A z = some (c.change, c.query) ∧ c.multiplier = a := by
  cases c
  unfold request
  cases Rect.prepare A z with
  | none => simp
  | some pair =>
    obtain ⟨D, Q⟩ := pair
    simp [and_comm, and_left_comm, eq_comm]

theorem request_rejected_iff {z : GFH.Residues n p} {a : ℤ} :
    request A z a = .rejected ↔ Rect.prepare A z = none := by
  unfold request
  cases Rect.prepare A z <;> simp

theorem decode_zero (c : Call m n) : c.decode 0 = 0 := by
  rw [Call.decode, Forced.computeDecode_eq, Forced.decode, Matrix.mulVec_zero,
    Forced.coreCoords_zero, Forced.scale_eq, smul_zero]

end CVPRelease.NetTape
