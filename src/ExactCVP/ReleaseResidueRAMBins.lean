import ExactCVP.ReleaseResidueRAMRuns

/-! Link the stored words to the valid-bin branch of the movement tape.
The caller has already selected the modulus and signed multiplier. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {rows : ℕ} {a b : NetTape.Bin H} {t : NetTape.Bits (H+16)}
    {sign : NetTape.Bits (H+1)}

def candidate (a : NetTape.Bin H) (t : NetTape.Bits (H+16)) :=
  Range.candidate (a.val+16) (NetTape.offset (a.val+16) t)

def multiplier (b : NetTape.Bin H) (sign : NetTape.Bits (H+1)) :=
  Range.signedCandidate b.val (NetTape.signed b.val sign)

theorem candidate_pos (a : NetTape.Bin H) (t : NetTape.Bits (H+16)) :
    0 < candidate a t := Mixture.candidate_pos _ _

theorem candidate_small (ha : a.val ≤ H) (t : NetTape.Bits (H+16)) :
    candidate a t < 2 ^ (H+17) := by
  refine (Finset.mem_Ico.mp (Range.candidate_mem _ (NetTape.offset (a.val+16) t))).2.trans_le ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ha 17)

/-- Interpret the output block in the type expected by the downstream builder. -/
def readBack (n p dst : ℕ) (m : ℕ → ℤ) : GDD.External.GFH.Residues n p :=
  fun i => Residue.digit p (m (dst+i.val)).toNat

theorem Result.read_back (r : Result p src dst x u) (hp : 0 < p) :
    readBack n p dst u = Residue.paddedDraw n p H 1 x := by
  let : NeZero p := ⟨hp.ne'⟩
  funext i
  apply ZMod.val_injective
  rw [readBack, Residue.digit_val, r.cells, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)

theorem Result.atBins (A : Spec.Basis rows n) (ha : a.val ≤ H) (hb : b.val ≤ H)
    (r : Result (candidate a t) src dst x u) (mul : u 222 = multiplier b sign) :
    NetTape.atBins A H a b t x sign =
      NetTape.request A (readBack n (candidate a t) dst u) (u 222) := by
  rw [r.read_back (candidate_pos a t), mul, NetTape.atBins, ite_eq_left ⟨ha, hb⟩]
  rfl

/-- Both bin values are valid. The multiplier and flag passed through RAM
are the same ones used on entry, even when the draw rejects. -/
theorem atBins_runs (A : Spec.Basis rows n) (ha : a.val ≤ H) (hb : b.val ≤ H)
    (l : Layout n H src dst) (e : Entry m (candidate a t) src dst x)
    (mul : m 222 = multiplier b sign) :
    Runs (window n H src dst) residueText m (budget n H) (writes dst n) (fun u =>
      Result (candidate a t) src dst x u ∧ u 220 = m 220 ∧ u 222 = multiplier b sign ∧
      NetTape.atBins A H a b t x sign =
        NetTape.request A (readBack n (candidate a t) dst u) (u 222)) := by
  apply (runs (candidate_pos a t) (candidate_small ha t) l e).result
  intro u fr out
  have kept := (fr 222 (l.abi (by decide) (by decide))).trans mul
  exact ⟨out, fr 220 (l.abi (by decide) (by decide)), kept, out.atBins A ha hb kept⟩

/-- Starting address of the fourth block of a full tape. -/
def residueBase (base H : ℕ) :=
  base + NetTape.binBits H + NetTape.binBits H + (H+16)

theorem unpack_tags {base : ℕ} {bits : NetTape.Tape n H}
    (tagged : TapeRAM.Resident m base bits)
    (h : NetTape.unpack n H bits = (a, b, t, x, sign)) :
    Pilot.B.Tagged m (residueBase base H) (List.ofFn x) := by
  have hx := congrArg (fun y : NetTape.Blocks n H => y.2.2.2.1) h
  change (NetTape.unpack n H bits).2.2.2.1 = x at hx
  subst x
  apply Draw.tagged_ofFn_iff.mpr
  intro i
  have tag := tagged
    ((((i.castAdd (H+1)).natAdd (H+16)).natAdd (NetTape.binBits H)).natAdd (NetTape.binBits H))
  simp only [Fin.val_natAdd, Fin.val_castAdd, ← Nat.add_assoc] at tag
  exact tag

/-- A full resident tape can be used in place, with the residue base already
installed by the caller. This connects the output to the complete host plan. -/
theorem tape_runs (A : Spec.Basis rows n) {base : ℕ} {bits : NetTape.Tape n H}
    (tagged : TapeRAM.Resident m base bits)
    (h : NetTape.unpack n H bits = (a, b, t, x, sign)) (ha : a.val ≤ H) (hb : b.val ≤ H)
    (l : Layout n H (residueBase base H) dst)
    (count : m 210 = (n : ℤ)) (height : m 211 = (H : ℤ))
    (modulus : m 221 = (candidate a t : ℤ)) (mul : m 222 = multiplier b sign)
    (source : m 223 = (residueBase base H : ℤ)) (target : m 225 = (dst : ℤ)) :
    Runs (window n H (residueBase base H) dst) residueText m (budget n H) (writes dst n)
      (fun u => Result (candidate a t) (residueBase base H) dst x u ∧
        u 220 = m 220 ∧ u 222 = multiplier b sign ∧ NetTape.prepare A H bits =
          NetTape.request A (readBack n (candidate a t) dst u) (u 222)) := by
  rw [NetTape.prepare_blocks A bits h]
  exact atBins_runs A ha hb l ⟨count, height, modulus, source, target, unpack_tags tagged h⟩ mul

#print axioms candidate
#print axioms multiplier
#print axioms Residue.digit
#print axioms Residue.paddedDraw
#print axioms readBack
#print axioms residueBase
#print axioms atBins_runs
#print axioms tape_runs

end CVPRelease.ResidueRAM
