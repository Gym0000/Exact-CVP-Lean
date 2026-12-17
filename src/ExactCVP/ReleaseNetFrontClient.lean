import ExactCVP.ReleaseNetFrontRuns

/-! # A direct client of the physical return

The residue algorithm is used only in the specification of the continuation.
It receives its modulus, multiplier and tape address from the return bank.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

variable {d : ℕ}

/-- Observe the physical slice described by 223 and 224. The total prefix
operation can extend a short slice by false. On a certified return the
declared length is exactly the requested reservation. -/
def readReserved (k : ℕ) (m : ℕ → ℤ) : Bits k :=
  Residue.prefixBits k (fun i : Fin (m 224).toNat => decide (m ((m 223).toNat + i.val) = 2))

/-- Abstract client specification, with the existing one-attempt residue draw.
No additional RAM instructions are included in the front end. -/
def continuation (A : Spec.Basis d n) (H : ℕ) (m : ℕ → ℤ) :
    NetTape.Plan d n :=
  if m 220 = 1 then
    NetTape.request A (Residue.paddedDraw n (m 221).toNat H 1
      (readReserved (Residue.budget n H 1) m)) (m 222)
  else .padding

namespace Result

variable (r : Result p x m)
include r

theorem block :
    (m 223).toNat = p + 2 * binBits H + (H+16) ∧
    (m 224).toNat = n * (H+17) ∧
    TapeRAM.Resident m (m 223).toNat (residueBlock x) ∧
    readReserved (Residue.budget n H 1) m = residueBlock x := by
  rw [r.residue, r.reserved, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨by unfold resPtr modPtr; omega, by simp [Residue.budget], r.resident, ?_⟩
  rw [readReserved, r.reserved, Int.toNat_natCast, Residue.prefixBits_eq le_rfl]
  funext i
  change decide (m ((m 223).toNat + i.val) = 2) = residueBlock x i
  rw [r.residue, Int.toNat_natCast, r.resident i]
  cases residueBlock x i <;> rfl

theorem active_values (flag : m 220 = 1) :
    m 221 = (modulus x : ℤ) ∧ m 222 = multiplier x ∧
    0 < (m 221).toNat ∧ Residue.bitCount n (m 221).toNat 1 ≤ (m 224).toNat := by
  have valid := r.active_iff.mp flag
  have out := r.good valid
  refine ⟨out.modulus, out.multiplier, ?_⟩
  rw [out.modulus, r.reserved, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨Mixture.candidate_pos _ _, Residue.candidate_bitCount_le n 1 valid.1 _⟩

/-- Dyadic ranges of the two actual signed RAM words. In particular the
modulus has at most H + 17 bits and the multiplier is never zero. -/
theorem ranges (flag : m 220 = 1) :
    2^(u x + 16) ≤ (m 221).toNat ∧ (m 221).toNat < 2^(u x + 17) ∧
    2^v x ≤ (m 222).natAbs ∧ (m 222).natAbs < 2^(v x + 1) ∧
    (m 221).toNat.size ≤ H+17 ∧ (m 222).natAbs.size ≤ H+1 := by
  obtain ⟨hu, hv⟩ := r.active_iff.mp flag
  obtain ⟨hP, ha, _⟩ := r.active_values flag
  have abs : (m 222).natAbs = absCandidate x := by
    rw [ha, multiplier_eq]
    split <;> simp
  have hp := Finset.mem_Ico.mp (Range.candidate_mem (u x+16) (NetTape.offset (u x+16) (offsetBlock x)))
  have hm := Finset.mem_Ico.mp (Range.candidate_mem (v x) (NetTape.word (magnitudePrefix x)))
  rw [hP, Int.toNat_natCast, abs, pow_succ' 2 (u x+16), pow_succ' 2 (v x)]
  exact ⟨hp.1, hp.2, hm.1, hm.2,
    (candidate_width (NetTape.offset (u x+16) (offsetBlock x))).trans (by omega),
    (candidate_width (NetTape.word (magnitudePrefix x))).trans (by omega)⟩

theorem prepare (A : Spec.Basis d n) :
    continuation A H m = NetTape.prepare A H x := by
  rw [continuation, NetTape.prepare, NetTape.atBins]
  change (if m 220 = 1 then _ else _) =
    if u x ≤ H ∧ v x ≤ H then NetTape.forModulus A H (v x) (modulus x)
      (residueBlock x) (signedBlock x) else .padding
  by_cases valid : u x ≤ H ∧ v x ≤ H
  · have out := r.good valid
    rw [ite_eq_left out.active, ite_eq_left valid, out.modulus, out.multiplier,
      Int.toNat_natCast, r.block.2.2.2]
    rfl
  · rw [ite_eq_right (mt r.active_iff.mp valid), ite_eq_right valid]

theorem padding_prepare (A : Spec.Basis d n) :
    m 220 = 0 ↔ NetTape.prepare A H x = .padding := by
  rw [r.padding_iff]
  exact (NetTape.prepare_padding_iff A (x := x) (u := (unpack n H x).1)
    (v := (unpack n H x).2.1) (t := offsetBlock x) (r := residueBlock x)
    (s := signedBlock x) rfl).symm

/-- The query builder may still reject an active draw. Its decision is
separate from the RAM's bin flag. -/
theorem ask_iff (A : Spec.Basis d n) (c : NetTape.Call d n) :
    NetTape.prepare A H x = .ask c ↔ m 220 = 1 ∧
      Rect.prepare A (Residue.paddedDraw n (m 221).toNat H 1
        (readReserved (Residue.budget n H 1) m)) = some (c.change, c.query) ∧
      c.multiplier = m 222 := by
  rw [← r.prepare A, continuation]
  split
  next h => rw [and_iff_right h, NetTape.request_ask_iff]
  next h => simp [h]

/-- Expanded contract phrased entirely with the five blocks of the caller's unpacking. -/
theorem unpacked {a b : NetTape.Bin H} {t : Bits (H+16)}
    {y : Bits (Residue.budget n H 1)} {s : Bits (H+1)}
    (split : unpack n H x = (a,b,t,y,s)) :
    m 214 = (a.val : ℤ) ∧ m 215 = (b.val : ℤ) ∧
    (m 220 = 1 ↔ a.val ≤ H ∧ b.val ≤ H) ∧
    (m 220 = 0 ↔ H < a.val ∨ H < b.val) ∧
    m 223 = ((p + 2*binBits H + (H+16) : ℕ) : ℤ) ∧
    m 224 = ((n*(H+17) : ℕ) : ℤ) ∧ TapeRAM.Resident m (m 223).toNat y ∧
    (m 220 = 1 → m 221 = (Range.candidate (a.val+16) (NetTape.offset (a.val+16) t) : ℤ) ∧
      m 222 = Range.signedCandidate b.val (NetTape.signed b.val s)) := by
  have hu : u x = a.val := by rw [u, split]
  have hv : v x = b.val := by rw [v, split]
  have ht : offsetBlock x = t := by rw [offsetBlock, split]
  have hs : signedBlock x = s := by rw [signedBlock, split]
  have hy : residueBlock x = y := by rw [residueBlock, split]
  refine ⟨r.left.trans (congrArg Nat.cast hu), r.right.trans (congrArg Nat.cast hv),
    by rw [r.active_iff, hu, hv], by rw [r.padding_iff, hu, hv], ?_, ?_,
    hy ▸ r.block.2.2.1, fun flag => ?_⟩
  · rw [r.residue]
    unfold resPtr modPtr
    omega
  · rw [r.reserved, Residue.budget, one_mul]
  · obtain ⟨hP, hm, _⟩ := r.active_values flag
    rw [hP, hm, modulus, multiplier, hu, hv, ht, hs]
    exact ⟨rfl, rfl⟩

end Result

/-- No rank, basis independence, primality or service hypotheses are needed. -/
theorem prepare_runs (A : Spec.Basis d n) (b : Bounds w p n H) (e : Entry m p x) :
    Runs w frontText m (budget H) writes (fun z => Result p x z ∧
      continuation A H z = NetTape.prepare A H x ∧
      (z 220 = 0 ↔ NetTape.prepare A H x = .padding) ∧
      (z 220 = 1 → 0 < (z 221).toNat ∧
        Residue.bitCount n (z 221).toNat 1 ≤ (z 224).toNat)) :=
  (front_runs b e).result fun _ _ r =>
    ⟨r, r.prepare A, r.padding_prepare A, fun flag => (r.active_values flag).2.2⟩

#print axioms readReserved
#print axioms continuation
#print axioms Result.block
#print axioms Result.unpacked
#print axioms Result.prepare
#print axioms Result.ask_iff
#print axioms prepare_runs
end CVPRelease.NetFront
