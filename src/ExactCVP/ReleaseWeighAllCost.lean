import ExactCVP.ReleaseWeighAllPlaced

/-!
# Concrete polynomial charges

Recheck the layout with the exclusive end of the last array as the address
limit. Widening the resulting execution certificate does not change its path.
In particular an unnecessarily large caller window does not inflate the bound.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

variable {W V : Window} {s z : State} {P : Program} {n budget : ℕ}
    {prog : Text} {E : Finset ℕ} {post keep : Memory → Prop}

theorem Charged.runs (h : Charged W prog s budget E post keep z n) :
    Runs W prog s.mem budget E post :=
  ⟨z.mem, n, h.steps, h.count, h.result, h.frame, h.written⟩

theorem span_mono {L : ℕ} (h : Span W L P s z n) (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width) :
    Span V L P s z n := by
  have addr : addressBits (max W.hi L) ≤ addressBits (max V.hi L) :=
    Nat.size_le_size (max_le_max hi le_rfl)
  have word : (W.env L).width ≤ (V.env L).width := by
    simp only [Window.env]
    omega
  have price : W.unit L ≤ V.unit L := by
    unfold Window.unit LinftySVP.Layered.price
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)
  exact ⟨h.run, h.prefix.mono hi word, h.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right n price) _)⟩

/-- The same return and count in every larger window, without changing the placement. -/
theorem Charged.mono (h : Charged W prog s budget E post keep z n)
    (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width) :
    Charged V prog s budget E post keep z n := by
  refine ⟨h.count, ?_, h.pc, h.live, h.result, h.frame, h.written, ?_⟩
  · intro x hx
    obtain ⟨y, mem, pc, live, placed⟩ := h.steps x hx
    exact ⟨y, mem, pc, live, fun P running code L limit =>
      span_mono (placed P running code L limit) hi wide⟩
  · intro P code
    obtain ⟨run, wr, during, trace, peak, all⟩ := h.placed P code
    refine ⟨run, wr, during, trace, peak, ?_⟩
    intro L limit
    have span := span_mono (all L limit).1 hi wide
    have time := span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.count) _)
    exact ⟨span, time, peak.trans (by omega)⟩

/-- A proof window covering just the addressed memory, independent of the initial peak. -/
def window (hi w t b : ℕ) : Window := ⟨258, hi, width w t b, by decide⟩

/-- A is the larger of the code and data address widths. -/
def unitCost (w t b A : ℕ) := 1 + 3*A + Nat.pow (width w t b + A + 3) 2

theorem unit_eq (hi w t b L : ℕ) :
    (window hi w t b).unit L = unitCost w t b (addressBits (max hi L)) := rfl

/-- The actual clock and peak are bounded using the smaller proof window
and the exact end of code. No bound on other memory or program words occurs. -/
def Priced (hi w t b : ℕ) (prog : Text) (s z : State) (budget : ℕ) : Prop :=
  let A := addressBits (max hi (s.pc + (lowered prog).size))
  let cost := unitCost w t b A * budget
  z.time ≤ s.time + cost ∧ z.peak ≤ max s.peak (space s.mem + 2*cost)

variable {hi w t b a d c N : ℕ} {v : Fin N → Fraction} {Q : Fraction}

theorem Charged.priced (h : Charged (window hi w t b) prog s budget E post keep z n)
    (code : At P s.pc (fragment ctl (lowered prog) s.pc)) :
    Priced hi w t b prog s z budget := by
  obtain ⟨_, _, _, _, _, all⟩ := h.placed P code
  exact (all _ le_rfl).2

def tableEnd (a d N : ℕ) := max (a+2*N) (d+N)

def fullEnd (a d c N : ℕ) := max (tableEnd a d N) (c+N)

theorem Layout.tight (layout : Layout W a d N) (w t b : ℕ) :
    Layout (window (tableEnd a d N) w t b) a d N :=
  ⟨⟨layout.high, le_max_left ..⟩, layout.dst, layout.separated, le_max_right ..⟩

theorem FullLayout.tight (layout : FullLayout W a d c N) (w t b : ℕ) :
    FullLayout (window (fullEnd a d c N) w t b) a d c N :=
  ⟨⟨⟨layout.high, (le_max_left ..).trans (le_max_left ..)⟩, layout.dst,
    layout.separated, (le_max_right ..).trans (le_max_left ..)⟩,
    layout.cumulative, layout.srcApart, layout.dstApart, le_max_right ..⟩

/-- The two-pass release with a bound linear in N and polynomial in the widths. -/
theorem placed (layout : Layout W a d N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs s.mem a d b v Q)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z n, Charged W text s (ticks N b) (writes d N) (Result a d b v hN Q)
      (fun m => Inputs m a d b v Q ∧ HighFrame s.mem (rg d N) m) z n ∧
      Priced (tableEnd a d N) w t b text s z (ticks N b) := by
  have lim : tableEnd a d N ≤ W.hi := max_le layout.top layout.writeEnd
  obtain ⟨z, n, h⟩ := execution (layout.tight w t b)
    (by simp [Window.env, window]; omega) hN hQ hv ht hb input live
  exact ⟨z, n, h.mono lim wide, h.priced code⟩

/-- Inclusive execution with the same price per instruction and its own exact code end. -/
theorem full_placed (layout : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs s.mem a d b v Q)
    (addr : s.mem 223 = (c : ℤ)) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered fullText) s.pc)) :
    ∃ z n, Charged W fullText s (fullTicks N b) (fullWrites d c N) (FullResult a d c b v hN Q)
      (fun m => (Inputs m a d b v Q ∧ m 223 = (c : ℤ)) ∧
        HighFrame s.mem (rg d N ∪ rg c N) m) z n ∧
      Priced (fullEnd a d c N) w t b fullText s z (fullTicks N b) := by
  have lim : fullEnd a d c N ≤ W.hi := max_le (max_le layout.top layout.writeEnd) layout.cumEnd
  obtain ⟨z, n, h⟩ := full_execution (layout.tight w t b) le_rfl hN hQ hv ht hb input addr live
  exact ⟨z, n, h.mono lim wide, h.priced code⟩

#print axioms unitCost
#print axioms window
#print axioms Charged.runs
#print axioms placed
#print axioms full_placed

end CVPRelease.WeighAll
