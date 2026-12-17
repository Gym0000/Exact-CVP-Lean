import ExactCVP.ReleasePickScanRuns

/-! # Logarithmic address costs, uniform field bounds and total price -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open ScalarBounds (size_add size_mul bits_eq_size)
open CVP.Parameters (ell)

variable {m b H n i D fuel ticks L : ℕ} {d : Arrays} {a : Fin m → Fraction}
  {p : Fraction} {P : Program} {s z : State} {t : Text} {E : Finset ℕ} {xs : Fin m → ℚ}
  {q : ℚ}

/-- Sum of input address lengths, including the host's code bound. -/
def addrBits (d : Arrays) (m L : ℕ) :=
  ScalarBounds.bits d.nb + ScalarBounds.bits d.ns + ScalarBounds.bits d.db +
  ScalarBounds.bits d.ds + ScalarBounds.bits m + ScalarBounds.bits L + 16

theorem addr_le (d : Arrays) (m L : ℕ) :
    addressBits (max (cells d m) L) ≤ addrBits d m L := by
  let A := addrBits d m L - 16
  have sz : d.nb.size ≤ A ∧ d.ns.size ≤ A ∧ d.db.size ≤ A ∧ d.ds.size ≤ A ∧
      m.size ≤ A ∧ L.size ≤ A ∧ m.size + d.ns.size ≤ A ∧ m.size + d.ds.size ≤ A := by
    simp only [A, addrBits, bits_eq_size]
    omega
  obtain ⟨nb, ns, db, ds, count, host, x, y⟩ := sz
  have num : (d.num m).size ≤ A+1 := size_add nb ((size_mul le_rfl le_rfl).trans x)
  have den : (d.den m).size ≤ A+1 := size_add db ((size_mul le_rfl le_rfl).trans y)
  have tag : Nat.size 257 ≤ A+9 := (show Nat.size 257 ≤ 9 by decide).trans (by omega)
  have h0 := size_add tag (count.trans (by omega))
  have h1 := size_add h0 (num.trans (by omega))
  have h2 := size_add h1 (ns.trans (by omega))
  have h3 := size_add h2 (den.trans (by omega))
  have h4 : (cells d m).size ≤ A+14 := size_add h3 (ds.trans (by omega))
  have room : A+14 ≤ addrBits d m L := by unfold A addrBits; omega
  apply le_trans _ room
  rcases le_total (cells d m) L with le | le
  · rw [max_eq_right le]
    exact host.trans (by omega)
  · rw [max_eq_left le]
    exact h4

/-- The power input has exactly this many bits. -/
theorem power_bits (n i : ℕ) : (power n i).size = ell n * (24*i) + 1 := by
  change (Pick.N n ^ (24*i)).size = _
  rw [Pick.N_eq, ← pow_mul, Nat.size_pow]

theorem ell_bits (n : ℕ) : ell n ≤ n.size + 2 := by
  rw [CVP.Parameters.ell, ScalarBounds.clog_two_eq_size]
  exact (Nat.size_le_size (Nat.sub_le (2*n) 1)).trans
    ((size_mul (show Nat.size 2 ≤ 2 by decide) le_rfl).trans (by omega))

/-- A single field allowance works at each index of the upcoming loop. -/
def uniformBits (a : Fin m → Fraction) (p : Fraction) (n : ℕ) :=
  let r := ScalarBounds.bits n + 2
  fieldBits a p + r + 24 * Nat.pow r 4 + 1

theorem uniform_fit (hi : i ≤ Pick.count n) :
    pairBits a p n i ≤ uniformBits a p n := by
  have e := ell_bits n
  rw [Pick.count_eq] at hi
  have product : ell n * (24*i) ≤ 24 * (n.size+2)^4 := by
    calc
      _ ≤ (n.size+2) * (24*(n.size+2)^3) := Nat.mul_le_mul e
        (Nat.mul_le_mul_left _ (hi.trans (Nat.pow_le_pow_left e _)))
      _ = _ := by ring
  simp only [pairBits, uniformBits, bits_eq_size, Nat.pow_eq, max_le_iff, power_bits,
    Pick.N_eq, Nat.size_pow]
  omega

theorem scanTicks_le (xs : Fin m → ℚ) (b : ℕ) (q : ℚ) :
    scanTicks (Pick.visits (Pick.scan xs b q)) ≤ 9+17*m := by
  rw [scanTicks_eq]
  unfold Pick.visits
  omega

/-- A caller may use the same window, frame and tick allowance throughout
the candidate search. -/
theorem uniform_run {u : Memory} (hi : i ≤ Pick.count n) (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p q) (h : PairInput a d p n i u) :
    Runs (window d m (pairWidth (uniformBits a p n))) pair u (34+34*m) pairWrites
      (fun v => Output xs q n i v ∧ PairInput a d p n i v) :=
  (pair_run (tight ..) (uniform_fit hi) sep hx hs h).mono (Finset.Subset.refl _)
    (visitsCost_le ..) (fun _ _ out => out)

/-- Polynomial budget for an arbitrary placement, with width D and at
most T instructions. Only the bit lengths of addresses enter this result. -/
theorem Execution.budget {T : ℕ}
    (e : Execution (window d m D) t E P s z fuel ticks L) (ht : ticks ≤ T) :
    let A := addrBits d m L
    fuel ≤ T ∧ z.time ≤ s.time + (1+3*A+(D+A+3)^2)*T ∧
      z.peak ≤ max s.peak (space s.mem + E.card*(2*(D+A+2)+11)) ∧
      ∀ j ≤ fuel, ∀ v ∈ (run P j s).support, ∀ r,
        v.mem r = s.mem r ∨ bits (v.mem r) ≤ 2*(D+A+2)+1 := by
  intro A
  have addr := addr_le d m L
  have wd : ((window d m D).env 0).width ≤ D+A+2 := by
    apply Nat.add_le_add_right
    exact Nat.add_le_add_left ((Nat.size_le_size (max_le_max_left (cells d m)
      (Nat.zero_le L))).trans addr) _
  refine ⟨e.count.trans ht,
    e.time.trans (Nat.add_le_add_left (ReverseRAM.charge_mono addr ht) _),
    e.peak.trans (max_le_max_left _ (Nat.add_le_add_left ?_ _)), ?_⟩
  · exact Nat.mul_le_mul_left _ (by omega)
  · intro j hj v hv r
    exact ((e.resources j hj v hv).1 r).imp_right (fun h => h.trans (by omega))

theorem pairWidth_eq (H : ℕ) : pairWidth H = 36*H + 3 := by
  unfold pairWidth scanWidth
  omega

#print axioms uniformBits
#print axioms addrBits
#print axioms addr_le
#print axioms uniform_run
#print axioms Execution.budget

end CVPRelease.PickScan
