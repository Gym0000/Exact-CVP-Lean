import ExactCVP.ReleaseWeightJoinCost

/-! # Relocatable execution with the price of the caller's actual instructions -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- One count and return state witness the RAM execution, the prefix frame,
the charge, and the result. The proof window ends at the last array's exclusive end. -/
structure Execution (P : Program) (s z : State) (j p m h N w e f b : ℕ)
    (post keep : Memory → Prop) : Prop where
  here : At P s.pc (program s.pc)
  call : WeighAll.Charged (window (scoreBase p m h N) N w m h e f b)
    text s (ticks m h N b) (writes (scoreBase p m h N) N) post keep z j

variable {P : Program} {W : Window} {s z : State} {j p m h N w e f b : ℕ}
  {post keep : Memory → Prop}

namespace Execution

variable (x : Execution P s z j p m h N w e f b post keep)
include x

theorem runs (top : limit (scoreBase p m h N) N ≤ W.hi) (wide : width w m h e f b ≤ W.width) :
    Runs W text s.mem (ticks m h N b) (writes (scoreBase p m h N) N) post :=
  (x.call.mono (V := W) top wide).runs

theorem count : j ≤ N * (m*(10*h+17) + 201*b + 596) + 53 :=
  x.call.count.trans_eq (ticks_eq ..)

theorem returned : run P j s = PMF.pure z := (x.call.placed P x.here).1

theorem pc : z.pc = s.pc+261 := x.call.pc

theorem resume {fuel : ℕ} (enough : j ≤ fuel) :
    run P fuel s = run P (fuel-j) z := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, LinftySVP.Algorithm.run_add, x.returned, PMF.pure_bind]

theorem targets : WritePrefix P s j (writes (scoreBase p m h N) N) :=
  (x.call.placed P x.here).2.1

theorem during {i : ℕ} (hi : i ≤ j) {u : State} (hu : u ∈ (run P i s).support) :
    SameOutside (writes (scoreBase p m h N) N) s.mem u.mem ∧ keep u.mem :=
  (x.call.placed P x.here).2.2.1 i hi u hu

theorem trace :
    ∃ q op, GaussRAM.PriceTrace P s z j q op ∧
      z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (q i).mem (op i) :=
  (x.call.placed P x.here).2.2.2.1

theorem span (L : ℕ) (cover : s.pc+261 ≤ L) :
    Span (window (scoreBase p m h N) N w m h e f b) L P s z j :=
  ((x.call.placed P x.here).2.2.2.2.2 L cover).1

theorem words : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s j
    (limit (scoreBase p m h N) N) (wordBound p m h N w e f b s.pc) :=
  (x.span _ le_rfl).prefix

theorem elapsed : z.time ≤ s.time + unitCost p m h N w e f b s.pc * j :=
  (x.span _ le_rfl).time

theorem time : z.time ≤ s.time + budget p m h N w e f b s.pc :=
  x.elapsed.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ x.call.count) _)

theorem time_poly : z.time ≤ s.time + polynomial p m h N w e f b s.pc :=
  x.time.trans (Nat.add_le_add_left (budget_le ..) _)

theorem peak : z.peak ≤ max s.peak (space s.mem + 2*(z.time-s.time)) :=
  (x.call.placed P x.here).2.2.2.2.1

theorem peak_budget : z.peak ≤ max s.peak (space s.mem + 2*budget p m h N w e f b s.pc) := by
  have := x.time
  exact x.peak.trans (by omega)

end Execution

variable {n k : ℕ} {B : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff (n-k))} {Q : ℚ}

/-- A live call in an arbitrary surrounding image, for any positive precision. -/
theorem placed (full : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (pos : 0 < xs.length) (hq : 0 < Q) (hb : 0 < b) (high : 258 ≤ p)
    (size : Bounds B t k xs Q w e f) (entry : Input p B t k xs Q b s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z j, Execution P s z j p m (n-k) xs.length w e f b
      (Result p B t k xs pos Q b) (Input p B t k xs Q b) := by
  let W := window (scoreBase p m (n-k) xs.length) xs.length w m (n-k) e f b
  have cert := runs (W := W) full hk pos hq hb high le_rfl size le_rfl entry
  obtain ⟨z, j, call⟩ := WeighAll.charged clean live cert (keep := Input p B t k xs Q b)
    (fun _ fr => entry.keep high fr)
  exact ⟨z, j, code, call⟩

section Series

variable {d r : ℕ} {A : Basis m (15*d+r)} {ys : List (Coeff (15*d+r-k))}

/-- All source and descriptor words are protected in every prefix, including inside
the minimum, integer-series and inclusive sum loops. -/
theorem series_placed (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (pos : 0 < ys.length) (hq : 0 < Q) (high : 258 ≤ p)
    (size : Bounds A t k ys Q w e f) (entry : Input p A t k ys Q (precision ys.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z j, Execution P s z j p m (15*d+r-k) ys.length w e f (precision ys.length n)
      (SeriesResult p A t k ys pos Q n) (Input p A t k ys Q (precision ys.length n)) := by
  let W := window (scoreBase p m (15*d+r-k) ys.length) ys.length w m (15*d+r-k) e f
    (precision ys.length n)
  have cert := series_runs (W := W) full hk pos hq high le_rfl size le_rfl entry
  obtain ⟨z, j, call⟩ := WeighAll.charged clean live cert
    (keep := Input p A t k ys Q (precision ys.length n)) (fun _ fr => entry.keep high fr)
  exact ⟨z, j, code, call⟩

end Series

#print axioms Execution.runs
#print axioms Execution.count
#print axioms Execution.pc
#print axioms Execution.returned
#print axioms Execution.resume
#print axioms Execution.targets
#print axioms Execution.during
#print axioms Execution.trace
#print axioms Execution.span
#print axioms Execution.words
#print axioms Execution.elapsed
#print axioms Execution.time
#print axioms Execution.time_poly
#print axioms Execution.peak
#print axioms Execution.peak_budget
#print axioms placed
#print axioms series_placed
end CVPRelease.WeightJoin
