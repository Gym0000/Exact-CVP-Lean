import ExactCVP.ReleaseCleanSetupResident

/-! # The public cutoff and all-or-nothing payload behavior -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem Placed.result (p : Placed L D A t X V xs P s z k) :
    ∃ b, CleanJoint.Result b (bases D xs.length n) (params (limited D xs.length) xs.length n)
      (dst D xs.length n) A t X V xs z.mem := by
  obtain ⟨_, _, _, _, _, _, last⟩ := p.parts
  obtain ⟨mid, _, _, _, _, _, _, call⟩ := last.parts
  exact ⟨mid.mem, call.result⟩

theorem Placed.measure (p : Placed L D A t X V xs P s z k) :
    z.mem 22 = ((2^min (exponent D) xs.length.size : ℕ) : ℤ) ∧
    z.mem 46 + z.mem 22 = ((rawRows D A t xs).length : ℤ) ∧
    (0 < z.mem 46 ↔ 2^exponent D < (rawRows D A t xs).length) := by
  obtain ⟨_, h⟩ := p.result
  obtain ⟨_, pow, raw, _⟩ := h.measured
  change z.mem 22 = ((2^exponent (limited D xs.length) : ℕ) : ℤ) at pow
  change z.mem 46 + z.mem 22 = ((rawRows D A t xs).length : ℤ) at raw
  rw [limited_exp] at pow
  refine ⟨pow, raw, ?_⟩
  rcases le_total (exponent D) xs.length.size with le | le
  · rw [min_eq_left le] at pow
    omega
  · rw [min_eq_right le] at pow
    have lt : xs.length < 2^xs.length.size := Nat.size_le.mp le_rfl
    have := raw_le p.scale xs
    have := Nat.pow_le_pow_right (n := 2) (by decide) le
    omega

theorem Placed.equal_cap (p : Placed L D A t X V xs P s z k)
    (eq : (rawRows D A t xs).length = 2^exponent D) :
    z.mem 46 = 0 ∧ z.mem 22 = ((2^exponent D : ℕ) : ℤ) ∧
    Output D xs.length (rawRows D A t xs) z.mem := by
  have fits : 2^exponent D ≤ xs.length := eq.ge.trans (raw_le p.scale xs)
  have small := Nat.lt_size.mpr fits
  obtain ⟨pow, raw, _⟩ := p.measure
  rw [min_eq_left small.le] at pow
  have h : answer D A t xs = rawRows D A t xs := ite_eq_left eq.le
  exact ⟨by omega, pow, h ▸ p.out⟩

theorem Placed.overflow (p : Placed L D A t X V xs P s z k)
    (tooMany : 2^exponent D < (rawRows D A t xs).length) :
    0 < z.mem 46 ∧ z.mem 41 = 0 ∧ TrimRAM.readIDs z.mem = [] ∧
    TrimRAM.readRows n z.mem = [] ∧
    ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i < xs.length*n,
      b.mem (dst D xs.length n+i) = s.mem (dst D xs.length n+i) := by
  have pos := p.measure.2.2.mpr tooMany
  obtain ⟨_, h⟩ := p.result
  obtain ⟨count, ids, rows, _⟩ := h.cutoff.1 pos
  have eq := p.out.rows.symm.trans rows
  exact ⟨pos, count, ids, rows, fun _ le _ hb i hi => p.tail le hb i (by simp [eq]) hi⟩

theorem Placed.negative (p : Placed L D A t X V xs P s z k) (neg : D.b < 0) :
    z.mem 41 = 0 ∧ z.mem 46 = -z.mem 22 ∧ TrimRAM.readRows n z.mem = [] ∧
    ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i < xs.length*n,
      b.mem (dst D xs.length n+i) = s.mem (dst D xs.length n+i) := by
  have hm : margin D < 0 := div_neg_of_neg_of_pos (by exact_mod_cast neg) (by exact_mod_cast p.qpos)
  have raw : rawRows D A t xs = [] := CleanList.trim_negative A t hm _
  have eq : answer D A t xs = [] := by simp [answer, raw, CleanList.checked]
  have count := p.out.count
  have diff := p.measure.2.1
  rw [raw, List.length_nil, Int.natCast_zero] at diff
  rw [eq] at count
  exact ⟨count, by omega, p.out.rows.trans eq, fun _ le _ hb i hi => p.tail le hb i (by simp [eq]) hi⟩

theorem empty_placed (h : High D 0 m n) (input : Input D X V [] s.mem)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) D A t X V [] P s z k ∧
      z.mem 215 = 0 ∧ z.mem 220 = 0 ∧ z.mem 41 = 0 ∧ z.mem 22 = 1 ∧
      TrimRAM.readRows n z.mem = [] ∧ z.mem 248 = ((D.free+3*2^n : ℕ) : ℤ) ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i, 256 < i → b.mem i = s.mem i := by
  obtain ⟨z, k, p⟩ := placed h input scale qpos live code le_rfl
  obtain ⟨_, out⟩ := p.result
  obtain ⟨count, low, zero, _, read, _⟩ :=
    CleanJoint.no_winners out ((scale.gather []).symm.trans rfl)
  have pow := p.measure.1
  have next := p.out.next
  rw [nextFree_eq] at next
  refine ⟨z, k, p, count, low, zero, ?_, read, ?_, ?_⟩
  · simpa [show Nat.size 0 = 0 from rfl] using pow
  · simpa using next
  · intro j le b hb i hi
    apply p.phase.path.prefixFrame j le b hb
    rw [writes, exactWrites, Finset.mem_union, Finset.mem_union]
    exact not_or.mpr ⟨limit_away hi, not_or.mpr ⟨setup_away (.inl hi),
      CleanJoint.empty_high scale hi⟩⟩

#print axioms Placed.measure
#print axioms Placed.equal_cap
#print axioms Placed.overflow
#print axioms Placed.negative
#print axioms empty_placed

end CVPRelease.CleanSetup
