import ExactCVP.ReleaseRectPortsHost

/-! # Read back the real headers and ID arrays after the overwrite -/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)

namespace Boundary

open RectSetup.Boundary (cleared shift ys matrix target)
open LinftySVP.Algorithm (init_wellFormed run_add run_one)
open LabelMaterial (mids deltas idTable)
open DualDedup (kept)
open DedupPayload (group)
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open RecoverRows (Answer)
open Twice (prepare pairsLaw)
open Spec (Basis)

variable {r : ℕ}

def sample := host (RectSetup.code 681 ++ [.const 111 (-1), .halt])

theorem prepared (small : r = 3 ∨ r = 4) (old : ℕ → ℤ) :
    let s := start r old
    let p := bank src 300 r 1
    ∃ (k : ℕ) (t w u : State)
      (g : DualDedup.Group 300 cleared X shift (pairs r) (group X (pairs r)) t.mem),
      run sample (k+15+1+33) s = PMF.pure u ∧ u.pc = 719 ∧
      w.mem 22 = -1 ∧ w.mem 128 = t.mem 22 ∧ u.mem 199 = old 199 ∧
      RectSetup.Return sample p cleared g.arrays (tables small) shift w u ∧
      ∀ i ≥ 265, u.mem i = t.mem i := by
  intro s p
  let rest : Program := RectSetup.code 681 ++ [.const 111 (-1), .halt]
  obtain ⟨k, t, y, w, g, _, ret, path, pc, live, well, clobber, cnt, saved, _, high, raw⟩ :=
    transfer small old rest
  have here : Guest.Placed sample w.pc (RectSetup.code w.pc) := by
    rw [pc]
    exact Compile.placed_left (sites rest).2.2.2
  obtain ⟨u, out⟩ := RectSetup.placed raw live well here
  refine ⟨k, t, w, u, g, ?_, ?_, clobber, cnt, ?_, out, ?_⟩
  · change run (host rest) (k+15+1+33) s = PMF.pure u
    rw [run_add, path, PMF.pure_bind]
    exact out.run_eq
  · rw [out.physical.pc, pc]
  · exact (out.path.frame 199 (by rw [RectSetup.mem_writes]; decide)).trans saved
  · intro i hi
    exact (out.path.frame i (by rw [RectSetup.mem_writes]; omega)).trans
      ((high i hi).trans (ret.path.frame i (by rw [mem_writes]; omega)))

theorem move_words {s z : Memory} {i : ℕ} {l : List ℤ}
    (eq : ∀ a ≥ 265, z a = s a) (hi : 265 ≤ i) (w : WordsAt s i l) :
    WordsAt z i l :=
  fun j => (eq _ (hi.trans (Nat.le_add_right ..))).trans (w j)

/-- Three representatives on both sides, but the first pair on the left
is (0,0) and the first pair on the right is (0,1). -/
theorem equal_counts (old : ℕ → ℤ) :
    ∃ k u, run sample (k+15+1+33) (start 4 old) = PMF.pure u ∧ u.pc = 719 ∧
      u.mem 100 = 3 ∧ u.mem 101 = 3 ∧ u.mem 102 = 1 ∧ u.mem 199 = old 199 ∧
      u.mem 260 = 316 ∧ u.mem 261 = 340 ∧ u.mem 264 = 348 ∧ u.mem 111 = 349 ∧
      WordsAt u.mem 312 [-10,-6,-2] ∧ WordsAt u.mem 336 [-4,4,0] ∧
      WordsAt u.mem 316 [0,0,1,0,1,1] ∧ WordsAt u.mem 340 [0,1,1,0,1,1] := by
  obtain ⟨k, t, _, u, g, path, pc, _, _, saved, out, high⟩ :=
    prepared (r := 4) (.inr rfl) old
  obtain ⟨_, mw, mi⟩ := g.physical.mid.words
  obtain ⟨_, dw, di⟩ := g.physical.delta.words
  have raw := equal_kept
  unfold mid diff at raw
  rw [raw.1] at mw mi
  rw [raw.2] at dw di
  have hd := out.published.header
  have args := out.published.inputs
  exact ⟨k, u, path, pc, args.lenX, args.lenY, args.lenZ, saved, hd.mid, hd.diff,
    hd.dst, args.pad, move_words high (by decide) mw, move_words high (by decide) dw,
    move_words high (by decide) mi, move_words high (by decide) di⟩

theorem unequal_counts (old : ℕ → ℤ) :
    ∃ k u, run sample (k+15+1+33) (start 3 old) = PMF.pure u ∧ u.pc = 719 ∧
      u.mem 100 = 2 ∧ u.mem 101 = 3 ∧ u.mem 102 = 1 ∧ u.mem 199 = old 199 ∧
      u.mem 260 = 312 ∧ u.mem 261 = 330 ∧ u.mem 264 = 336 ∧ u.mem 111 = 337 ∧
      WordsAt u.mem 309 [-10,-6] ∧ WordsAt u.mem 327 [0,-4,4] ∧
      WordsAt u.mem 312 [0,0,1,0] ∧ WordsAt u.mem 330 [0,0,0,1,1,0] := by
  obtain ⟨k, t, _, u, g, path, pc, _, _, saved, out, high⟩ :=
    prepared (r := 3) (.inl rfl) old
  obtain ⟨_, mw, mi⟩ := g.physical.mid.words
  obtain ⟨_, dw, di⟩ := g.physical.delta.words
  have raw := unequal_kept
  unfold mid diff at raw
  rw [raw.1] at mw mi
  rw [raw.2] at dw di
  have hd := out.published.header
  have args := out.published.inputs
  exact ⟨k, u, path, pc, args.lenX, args.lenY, args.lenZ, saved, hd.mid, hd.diff,
    hd.dst, args.pad, move_words high (by decide) mw, move_words high (by decide) dw,
    move_words high (by decide) mi, move_words high (by decide) di⟩

variable {plan : Schedule} {Z : Program} {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ}

/-- At both nonempty test sizes the call can continue all the way through
the actual solver and decoder, starting from a negative value in 22. -/
theorem signed_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (small : r = 3 ∨ r = 4) (old : ℕ → ℤ) :
    let H := host (RectSetup.program 681 Z)
    let p := bank src 300 r 1
    let R := tables small
    R.Compatible ∧ ∃ (k : ℕ) (t w : State)
      (g : DualDedup.Group 300 cleared X shift (pairs r) (group X (pairs r)) t.mem),
      run H (k+15+1) (start r old) = PMF.pure w ∧ w.mem 22 = -1 ∧
      Raw p cleared g.arrays R shift w.mem ∧
      ∃ ν, Joint H Z T plan K p cleared g.arrays R shift w ν ∧
        ν.map (fun e => some (RecoverRows.read p.decoder 1 e.state.mem)) =
          pairsLaw matrix shift target target ![Rat.ofInt 0]
            (Nat.two_pow_pos (exponent 1)) (group X (pairs r)) ys Z T := by
  intro H p R
  obtain ⟨k, t, y, w, g, _, _, path, pc, live, well, clobber, _, _, _, _, raw⟩ :=
    transfer small old (RectSetup.program 681 Z)
  have here : Guest.Placed H w.pc (RectSetup.program w.pc Z) := by
    rw [pc]
    exact (sites _).2.2.2
  obtain ⟨ν, part, law⟩ := RectSetup.execute_pairs fit calls rate matrix target target
    ![Rat.ofInt 0] shift _ ys (positive small) (by decide) live well here raw
  exact ⟨compatible small, k, t, w, g, path, clobber, raw, ν,
    ⟨part, observed part, part.observed⟩, law⟩

end Boundary

#print axioms Boundary.sample
#print axioms Boundary.prepared
#print axioms Boundary.equal_counts
#print axioms Boundary.unequal_counts
#print axioms Boundary.signed_pairs

end CVPRelease.RectPorts
