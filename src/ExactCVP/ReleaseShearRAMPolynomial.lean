import ExactCVP.ReleaseShearRAMCost

/-!
# Polynomial widths and price

The tight window does not depend on caller storage outside the four
arrays. Descriptors can have arbitrary address widths. When the four
pointers also fit w bits, the prefix word and peak estimates below
involve just w and n per cell. Only the time estimate uses code addresses.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open ScalarBounds (size_add size_mul)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
variable {n k w : ℕ} {p : Pointers} {P : Program} {s z : State} {t : Text}
  {budget cells steps : ℕ} {E : Finset ℕ} {post keep : Memory → Prop}

/-- Optional uniform word bound on the four address inputs. -/
structure PointerBits (p : Pointers) (w : ℕ) : Prop where
  line : p.line.size ≤ w
  target : p.target.size ≤ w
  matrix : p.matrix.size ≤ w
  dst : p.dst.size ≤ w

private theorem max_size {a b u : ℕ} (ha : a.size ≤ u) (hb : b.size ≤ u) :
    (max a b).size ≤ u := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem PointerBits.limit_size (h : PointerBits p w) (hk : k ≤ n+1) :
    addressBits (limit p n k) ≤ w+2*n+5 := by
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hks : k.size ≤ n+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have stride : (rowLen n).size ≤ n+3 := by
    have two : Nat.size 2 ≤ 2 := by decide
    have twice := size_mul two hn
    exact size_add (two.trans (by omega : 2 ≤ n+2)) (twice.trans (by omega))
  have seg {a len : ℕ} (ha : a.size ≤ w) (hl : len.size ≤ 2*n+4) :
      (a+len).size ≤ w+2*n+5 :=
    size_add (ha.trans (by omega : w ≤ w+2*n+4)) (hl.trans (by omega))
  exact max_size (max_size (seg h.line ((size_mul hks hn).trans (by omega)))
    (seg h.target (hks.trans (by omega))))
    (max_size (seg h.matrix ((size_mul hn hn).trans (by omega)))
      (seg h.dst ((size_mul hks stride).trans (by omega))))

theorem PointerBits.env (h : PointerBits p w) (hk : k ≤ n+1) :
    ((window p n w k).env 0).width ≤ 3*w+3*n+8 := by
  rw [word_eq]
  have := h.limit_size hk
  omega

theorem PointerBits.extra (h : PointerBits p w) (hk : k ≤ n+1) (cells : ℕ) :
    ShearRAM.extra (window p n w k) cells ≤ cells * (7*w+8*n+23) := by
  rw [extra_eq]
  have := h.limit_size hk
  exact Nat.mul_le_mul_left _ (by omega)

/-- The placement contributes only its binary length. -/
theorem PointerBits.unit (h : PointerBits p w) (hk : k ≤ n+1) (L : ℕ) :
    (window p n w k).unit L ≤ unitCost n w (w+2*n+5+addressBits L) := by
  have le : addressBits (max (limit p n k) L) ≤ w+2*n+5+addressBits L :=
    max_size ((h.limit_size hk).trans (Nat.le_add_right ..)) (Nat.le_add_left ..)
  rw [unit_eq]
  unfold unitCost
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

/-- These are bounds on the actual states, with no hypothesis on
the magnitude of any untouched or not-yet-overwritten word. -/
theorem Execution.polynomial
    (e : Execution (window p n w k) t s budget E cells post keep z steps)
    (ptr : PointerBits p w) (hk : k ≤ n+1)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    let A := addressBits (s.pc+(lowered t).size)
    PrefixBounds P s steps (limit p n k) (3*w+3*n+8) ∧
    (∀ j ≤ steps, ∀ u ∈ (run P j s).support, ∀ r,
      u.mem r = s.mem r ∨ bits (u.mem r) ≤ 6*w+6*n+17) ∧
    z.time ≤ s.time + unitCost n w (w+2*n+5+A) * budget ∧
    z.peak ≤ max s.peak (space s.mem + cells*(7*w+8*n+23)) := by
  obtain ⟨data,time,peak,_⟩ := e.localBounds P code
  have ew := ptr.env hk
  refine ⟨data.operands.mono le_rfl ew, ?_,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ptr.unit hk _)) _),
    peak.trans (max_le_max le_rfl (Nat.add_le_add_left (ptr.extra hk _) _))⟩
  intro j hj u hu r
  exact (data.changed j hj u hu r).imp_right fun h => by omega

theorem batchTicks_polynomial (n w k : ℕ) :
    batchTicks n w k = k * (24*n^2 + 24*n*w + 63*n + 24*w + 68) + 7 := by
  rw [batchTicks_eq,ticks_eq]

#print axioms Execution.polynomial
#print axioms batchTicks_polynomial
end CVPRelease.ShearRAM
