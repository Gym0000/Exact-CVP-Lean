import ExactCVP.ReleaseGridFilterRuns

/-! # Host instruction prices and polynomial bounds -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open VarianceRAM (LocalPrefix)
open GaussRAM (PriceTrace)

/-- The largest grid and output addresses are bounded by twice the
entry frontier. The depth contributes only its binary length. -/
def addresses (a b d n L : ℕ) := WindowStep.addrBudget a n L + b.size + d.size + 6

def fee (a b d n L H j : ℕ) :=
  ReverseRAM.charge (addresses a b d n L) (WindowStep.dataBudget H (ScalarBounds.bits n))
    (ticks n j)

theorem addr_max {i j k : ℕ} (x : addressBits i ≤ k) (y : addressBits j ≤ k) :
    addressBits (max i j) ≤ k := by
  rcases le_total i j with le | le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

theorem address_le (l : Layout a p b n qs.length) (C : Cache n) (d L : ℕ) :
    addressBits (max (window a b d C qs).hi L) ≤ addresses a b d n L := by
  have cacheBound := WindowStep.addr_bound a n 0 L (Nat.zero_le _)
  have g := l.gridEnd
  have twice := ScalarBounds.size_add (le_refl b.size) (le_refl b.size)
  have deep := ScalarBounds.size_mul (show Nat.size 16 ≤ 5 by decide) (le_refl d.size)
  change addressBits (max (max (WindowStep.ceiling a n 0) (max (b+2*qs.length) (16*d))) L) ≤ _
  unfold addresses
  apply addr_max
  · apply addr_max
    · exact (Nat.size_le_size (le_max_left ..)).trans (cacheBound.trans (by omega))
    · apply addr_max
      · exact (Nat.size_le_size (show b+2*qs.length ≤ b+b by omega)).trans
          (twice.trans (by omega))
      · exact deep.trans (by omega)
  · exact (Nat.size_le_size (le_max_right ..)).trans (cacheBound.trans (by omega))

/-- Local placement data for a fixed returning text, with the actual
time sum in the host and the machine's charged prefix bounds. -/
structure Metered (W : Window) (code : Text) (E : Finset ℕ) (P : Program) (s z : State)
    (f L : ℕ) : Prop where
  pc : z.pc = s.pc + (lowered code).size
  live : z.halted = false
  path : Steps W code s.mem z.mem f
  span : Span W L P s z f
  pre : PrefixIn code s.mem f E
  stores : WritePrefix P s f E
  frame : SameOutside E s.mem z.mem
  localBounds : LocalPrefix P s.pc (s.pc+(lowered code).size) s f W.hi (W.env 0).width
  prices : ∃ states ops, PriceTrace P s z f states ops ∧
    z.time = s.time + ∑ i ∈ Finset.range f, instructionCost (states i).mem (ops i)

variable {code : Text} {E : Finset ℕ} {f L : ℕ} {post : Memory → Prop}

theorem metered (ok : VarianceRAM.checked (CenterRAM.image code) = true)
    (top : (lowered code).size ≤ W.hi) (h : Exact W code s.mem f E post)
    (live : s.halted = false) :
    ∃ z, post z.mem ∧ ∀ P, At P s.pc (fragment ctl (lowered code) s.pc) →
      ∀ L, s.pc+(lowered code).size ≤ L → Metered W code E P s z f L := by
  obtain ⟨u, path, out, frame, pre⟩ := h
  obtain ⟨z, mem, pc, running, go⟩ := path s rfl
  subst u
  refine ⟨z, out, fun P here L limit => ?_⟩
  have span := go P live here L limit
  have data := PickScan.local_prefix ok path live here
  rw [show (W.env (lowered code).size).width = (W.env 0).width by
    simp [Window.env, max_eq_left top]] at data
  obtain ⟨states, ops, tr⟩ := data.trace span.run
  exact ⟨pc, running live, path, span, pre, pre P s rfl live here, frame, data,
    states, ops, tr, tr.time⟩

theorem Metered.resume (e : Metered W code E P s z f L) (j : ℕ) :
    run P (f+j) s = run P j z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Metered.words (e : Metered W code E P s z f L)
    (hj : j ≤ f) {v : State} (hv : v ∈ (run P j s).support) (r : ℕ) :
    v.mem r = s.mem r ∨ bits (v.mem r) ≤ 2*(W.env 0).width+1 := by
  obtain ⟨states, ops, tr, _⟩ := e.prices
  rw [tr.path j hj] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  exact VarianceRAM.prefix_words tr e.localBounds e.pc j hj r

theorem Metered.cost (l : Layout a p b n qs.length)
    (e : Metered (window a b d C qs) text E P s z (fuel A d qs) L) :
    z.time ≤ s.time + fee a b d n L (fields C qs) qs.length := by
  apply e.span.time.trans
  apply Nat.add_le_add_left
  change ReverseRAM.charge (addressBits (max (window a b d C qs).hi L))
    (WindowStep.dataBudget (fields C qs) (ScalarBounds.bits n)) _ ≤ _
  have bound := address_le l C d L
  unfold fee ReverseRAM.charge
  apply Nat.mul_le_mul _ (fuel_le ..)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bound) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left bound _) _) 2)

#print axioms fee
#print axioms metered
#print axioms Metered.cost
#print axioms Metered.words

end CVPRelease.GridFilter
