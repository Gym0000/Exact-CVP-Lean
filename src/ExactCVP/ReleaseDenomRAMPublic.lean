import ExactCVP.ReleaseDenomRAMFields

/-!
# The exact integer inputs to Twice

The stored target slice serves either orientation. The other translate
has value zero at every coordinate and needs no extra memory.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis fractions rows cvpBits)
open CVPBase.Distance (denominator clear)
open Edge (ExactRun)

variable {r n s dst p : ℕ} {B : Basis r n} {t : Fin r → ℚ}
  {m u : Memory} {W : Window} {P : Program} {x z : State}

/-- One physical table interpreted simultaneously for both choices of side. -/
structure Prepared (B : Basis r n) (t : Fin r → ℚ) (dst : ℕ) (m : Memory) : Prop where
  common : m 220 = (Twice.inputDen B t : ℤ)
  exactDen : m 220 = (denominator B t : ℤ)
  positive : 0 < m 220
  matrix : ∀ t₁ t₂, Edge.TableAt m dst (Twice.prepare B t t₁ t₂).matrix
  left : Edge.RowAt m (dst+r*n) (Twice.prepare B t t 0).first
  right : Edge.RowAt m (dst+r*n) (Twice.prepare B t 0 t).second
  left_zero : (Twice.prepare B t t 0).second = 0
  right_zero : (Twice.prepare B t 0 t).first = 0
  width : bits (m 220) ≤ (cvpBits B t).length ∧
    ∀ i : Fin (r*n+r), bits (m (dst+i.val)) ≤ (cvpBits B t).length

theorem Written.prepared (h : Written s dst (pairs B t) m) : Prepared B t dst m := by
  have d := h.result.trans (congrArg Nat.cast (public_product B t))
  have target (i : Fin r) :
      m (dst+r*n+i.val) = clear (Twice.inputDen B t) (t i) := by
    rw [Nat.add_assoc]
    exact (h.table (Fin.natAdd (r*n) i)).trans
      ((public_scaled B t _).trans (congrArg _ (target_index B t i)))
  refine ⟨h.result.trans (congrArg Nat.cast (public_inputDen B t)), d,
    by rw [d]; exact_mod_cast CVPBase.Distance.denominator_pos B t,
    ?_, target, target, ?_, ?_, ?_⟩
  · intro t₁ t₂ i j
    rw [Nat.add_assoc]
    exact (h.table (Fin.castAdd r (offset i j))).trans
      ((public_scaled B t _).trans (congrArg (clear _) (matrix_index B t i j)))
  · funext i
    simp [Twice.prepare, clear]
  · funext i
    simp [Twice.prepare, clear]
  · rw [h.result]
    refine ⟨(product_bits _).trans (public_payload B t), fun i => ?_⟩
    rw [h.table i]
    exact (scaled_bits _ _).trans (public_payload B t)

/-- A direct projection to the chosen nonzero side, even when t itself is zero. -/
theorem Prepared.placement {t₁ t₂ : Fin r → ℚ} (h : Prepared B t dst m)
    (place : Twice.Placement t t₁ t₂) :
    let C := Twice.prepare B t t₁ t₂
    Edge.TableAt m dst C.matrix ∧
      (t₁ = t → t₂ = 0 → Edge.RowAt m (dst+r*n) C.first ∧ C.second = 0) ∧
      (t₁ = 0 → t₂ = t → C.first = 0 ∧ Edge.RowAt m (dst+r*n) C.second) ∧
      ∀ i : Fin r, m (dst+r*n+i.val) = C.first i + C.second i := by
  refine ⟨h.matrix _ _, ?_, ?_, ?_⟩
  · rintro rfl rfl
    exact ⟨h.left, h.left_zero⟩
  · rintro rfl rfl
    exact ⟨h.right_zero, h.right⟩
  · intro i
    rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [h.left_zero, Pi.zero_apply, add_zero]
      exact h.left i
    · rw [h.right_zero, Pi.zero_apply, zero_add]
      exact h.right i

theorem wire_env (B : Basis r n) (t : Fin r → ℚ) (width : (cvpBits B t).length ≤ W.width) :
    payload (pairs B t) ≤ (W.env 0).width := by
  apply (public_payload B t).trans
  simp only [Window.env]
  omega

/-- The public, header-stripped table at the assigned source. Both the
original words and descriptors are returned intact. -/
theorem public_run (lay : Layout W s dst (r*n+r)) (args : Args s dst (r*n+r) m)
    (data : WordsAt m s ((Input.fields B t).drop 2))
    (width : (cvpBits B t).length ≤ W.width) :
    Runs W denomText m (ticks (r*n+r)) (writes dst (r*n+r))
      (fun u => Written s dst (pairs B t) u ∧ Prepared B t dst u ∧
        WordsAt u s ((Input.fields B t).drop 2)) := by
  obtain ⟨u, path, out⟩ := denom_exact lay (parsed_ready args data) (wire_env B t width)
  refine path.runs ⟨out, out.prepared, fun i => ?_⟩
  have lt := i.isLt.trans_eq (after_length B t)
  exact (path.frame _ (lay.free (by omega) (by omega))).trans (data i)

/-- A reservation including the two dimension fields. The descriptor in 211
points past both, so neither header contributes to the product. -/
theorem header_run (high : 257 < p) (dest : 257 < dst)
    (srcEnd : p+2+2*(r*n+r) ≤ W.hi) (dstEnd : dst+(r*n+r) ≤ W.hi)
    (sep : Disjoint (rg p (2+2*(r*n+r))) (rg dst (r*n+r)))
    (args : Args (p+2) dst (r*n+r) m) (data : WordsAt m p (Input.fields B t))
    (width : (cvpBits B t).length ≤ W.width) :
    Runs W denomText m (ticks (r*n+r)) (writes dst (r*n+r))
      (fun u => Written (p+2) dst (pairs B t) u ∧ Prepared B t dst u ∧
        WordsAt u p (Input.fields B t)) := by
  have lay : Layout W (p+2) dst (r*n+r) := by
    refine ⟨by omega, dest, srcEnd, dstEnd, Finset.disjoint_left.mpr ?_⟩
    intro a ha
    rw [mem_rg] at ha
    exact Finset.disjoint_left.mp sep (mem_rg.mpr (by omega))
  apply (public_run lay args (parsed_tail data) width).result
  rintro u fr ⟨out, prepared, _⟩
  refine ⟨out, prepared, fun i => ?_⟩
  have len := i.isLt.trans_eq (Input.fields_length B t)
  unfold Input.fieldCount at len
  have no := Finset.disjoint_left.mp sep
    (show p+i.val ∈ rg p (2+2*(r*n+r)) from mem_rg.mpr (by omega))
  rw [mem_rg] at no
  exact (fr _ (by rw [mem_writes]; omega)).trans (data i)

/-- Executing at an arbitrary program counter with the wire length as
the entire payload allowance. -/
theorem public_placed (lay : Layout W s dst (r*n+r))
    (args : Args s dst (r*n+r) x.mem)
    (data : WordsAt x.mem s ((Input.fields B t).drop 2))
    (width : (cvpBits B t).length ≤ W.width)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed W P x z s dst (pairs B t) ∧ Prepared B t dst z.mem ∧
      z.time ≤ x.time + charge W.hi (x.pc+30) W.width (r*n+r) := by
  obtain ⟨z, h⟩ := placed_of_payload lay (parsed_ready args data) (wire_env B t width) live here
  exact ⟨z, h, h.result.prepared, h.time le_rfl⟩

#print axioms Written.prepared
#print axioms Prepared.placement
#print axioms public_run
#print axioms header_run
#print axioms public_placed

end CVPRelease.DenomRAM
