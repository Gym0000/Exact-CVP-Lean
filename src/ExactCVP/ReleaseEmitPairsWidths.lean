import ExactCVP.ReleaseEmitPairsBoundary

/-!
# Choosing the price envelope

The unsigned routes and the divisor can be arbitrarily large. Their
binary widths occur only in the price bound. They change neither the
instruction count nor the physical text.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology

variable {W : Window} {p : Bases} {m : Mem} {u n w b D L : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}
    {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}

/-- A proof-side choice of the smallest common route width. The RAM
does not scan the route table to compute this number. -/
def routeBits (R : Fin u → ℕ) : ℕ :=
  (List.ofFn fun i => ScalarBounds.bits (R i)).foldr max 0

theorem routeBits_le : routeBits R ≤ b ↔ ∀ i, (R i).size ≤ b := by
  have test (l : List ℕ) : l.foldr max 0 ≤ b ↔ ∀ a ∈ l, a ≤ b := by
    induction l with
    | nil => simp
    | cons a l ih => simp [max_le_iff, ih]
  rw [routeBits, test]
  simp [List.mem_ofFn, ScalarBounds.bits_eq_size]

theorem widths_of_forest (R : Fin u → ℕ) (hx : ∀ i, ForestBound.Fits w (X i)) :
    Widths w (routeBits R) X R :=
  ⟨fun i => (hx i).size, routeBits_le.mp le_rfl⟩

/-- A signed coefficient width suffices as external numerical data.
Choose the other widths directly from the route and divisor values. -/
theorem physical_auto (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (pos : 0 < D) (hx : ∀ i, ForestBound.Fits w (X i)) (live : s.halted = false)
    (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc)) (limit : s.pc+45 ≤ L) :
    ∃ z, Physical (priced W w (routeBits R) D) L P s p X R hs D w (routeBits R) z :=
  physical (lay.priced ..) data pos (widths_of_forest R hx) le_rfl live code limit

theorem auto_run (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (hx : ∀ i, ForestBound.Fits w (X i)) :
    Runs (priced W w (routeBits R) D) emitPairs m (ticks n hs.length) (writes p n hs.length)
      (Result p X R hs D w (routeBits R)) :=
  emitPairs_run (lay.priced ..) data pos (widths_of_forest R hx) le_rfl

/-- Width in terms of the input parameters, including arbitrary code placement. -/
theorem price_formula (hi L w b D : ℕ) :
    logCharge hi L w b D =
      1 + 3*(max hi L).size + (max w (max b D.size) + (max hi L).size + 3)^2 := by
  simp only [logCharge, ScalarBounds.bits_eq_size, payload_eq, Nat.pow_eq]

/-- If rows, routes and divisor share a payload width, the only other
variable in the per-instruction charge is the address width. -/
theorem common_price (hi L w D : ℕ) (hd : D.size ≤ w) :
    logCharge hi L w w D = 1 + 3*(max hi L).size + (w + (max hi L).size + 3)^2 := by
  rw [price_formula, max_eq_left hd, max_self]

theorem common_run (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (hx : Edge.FitsTable w X) (hr : ∀ i, (R i).size ≤ w)
    (hd : D.size ≤ w) (wide : w ≤ W.width) :
    Runs W emitPairs m (ticks n hs.length) (writes p n hs.length) (Result p X R hs D w w) :=
  emitPairs_run lay data pos ⟨hx, hr⟩ (by rw [payload_eq, max_eq_left hd, max_self]; exact wide)

#print axioms routeBits
#print axioms routeBits_le
#print axioms auto_run
#print axioms physical_auto
#print axioms common_run

end CVPRelease.EmitPairs
