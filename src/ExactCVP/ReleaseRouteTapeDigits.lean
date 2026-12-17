import ExactCVP.ReleaseRouteTapeDigit

/-! # From digit blocks to the exact path

Only cells in the read set must agree with the logical tape. In particular
a mark can occupy completely arbitrary physical words. No decision about
a mark, its type or its decoder is used in a guard.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem

variable {W : Window} {m v : Mem} {q p a b B k n : ℕ} {R S : Finset ℕ} {α : Type}

/-- Partial residency, indexed by absolute physical addresses. -/
def TaggedOn (m : Mem) (q : ℕ) (t : Bits n) (R : Finset ℕ) : Prop :=
  ∀ i, q+i.val ∈ R → m (q+i.val) = Pilot.B.tag (t i)

theorem tagged_on {t : Bits n} (h : Resident m q t) : TaggedOn m q t R :=
  fun i _ => h i

theorem TaggedOn.high {t : Bits (b+a)} (h : TaggedOn m q t R) (sub : S ⊆ R) :
    TaggedOn m (q+b) (cut a b t).1 S := by
  intro i hi
  rw [Nat.add_assoc] at hi ⊢
  exact h (Fin.natAdd b i) (sub hi)

theorem TaggedOn.block {t : Bits (b+a)} (h : TaggedOn m q t R) (sub : rg (q+b) a ⊆ R) :
    Resident m (q+b) (cut a b t).1 :=
  fun i => h.high sub i (mem_rg.mpr ⟨by omega, by omega⟩)

theorem TaggedOn.low {t : Bits (b+a)} (h : TaggedOn m q t R) (sub : S ⊆ R) :
    TaggedOn m q (cut a b t).2 S := fun i hi => h (Fin.castAdd a i) (sub hi)

theorem TaggedOn.keep {t : Bits n} (h : TaggedOn m q t R)
    (eq : ∀ x ∈ rg q n, v x = m x) : TaggedOn v q t R :=
  fun i hi => (eq _ (mem_rg.mpr ⟨by omega, by omega⟩)).trans (h i hi)

theorem cells_zero (q B p : ℕ) : routeCells q B p 0 = rg (q+B) (p+1) := by
  simp [routeCells]

theorem cells_succ (q B p k : ℕ) :
    routeCells q B p (k+1) =
      routeCells q B p k ∪ rg (q+recordBits B p k) (p+1) := by
  rw [routeCells, Nat.succ_mul (k+1), rg_split, recordBits_eq, ← Nat.add_assoc]
  rfl

theorem record_depth (B p k : ℕ) : k+1 ≤ recordBits B p k := by
  rw [recordBits_eq]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans (Nat.le_add_left ..)

theorem digits_succ (p j : ℕ) :
    digitsTicks p (j+1) = 1 + digitTicks p + 2 + digitsTicks p j := by
  rw [digitsTicks, digitsTicks, Nat.succ_mul]
  omega

/-- Already decoded higher digits are kept in a. The bound charges the
combined width of those digits and the entire unread path. -/
theorem digits_exact (f : Bits B → α) {t : Bits (recordBits B p k)}
    (lo : 256 < q) (hi : q+recordBits B p k ≤ W.hi)
    (wide : a.size + (k+1)*(p+1) ≤ (W.env 0).width)
    (one : m 26 = 1) (width : m 202 = (p : ℤ))
    (c : DigitCursor m (q+recordBits B p k) a (k+1))
    (tags : TaggedOn m q t (routeCells q B p k)) :
    ∃ v, Checked W digitsText m v (digitsTicks p (k+1)) digitWrites (routeCells q B p k) ∧
      DigitCursor v (q+B) (recordValue f t a) 0 := by
  have ctrl : ctl ∈ digitWrites := by decide
  induction k generalizing a m with
  | zero =>
    have room : 256 < W.hi := by omega
    have fit : a.size+(p+1) ≤ (W.env 0).width := by simpa using wide
    have rd : rg (q+B) (p+1) ⊆ routeCells q B p 0 := (cells_zero q B p).ge
    have tags' := TaggedOn.block (b := B) (a := p+1) tags rd
    rw [recordBits, ← Nat.add_assoc] at hi c
    obtain ⟨s, body, done⟩ := digit_exact (by omega) hi (by omega : 0 < W.hi)
      fit one width c tags' rd
    have off : (s.update ctl 1) 25 = 0 := by simpa using done.control.count
    have exit : Checked W digitsText (s.update ctl 1) ((s.update ctl 1).update ctl 1)
        3 digitWrites (routeCells q B p 0) := Checked.done (r := 25) room ctrl off
    rw [record_base, digits_succ, show digitsTicks p 0 = 3 by simp [digitsTicks]]
    exact ⟨_, Checked.more (r := 25) room ctrl c.count (by omega : 0 < W.hi) body exit,
      done.control.control⟩
  | succ k ih =>
    have room : 256 < W.hi := by omega
    have depth := record_depth B p (k+1)
    have hcount : k+1 < W.hi := by omega
    have rd : rg (q+recordBits B p k) (p+1) ⊆ routeCells q B p (k+1) := by
      rw [cells_succ]; exact Finset.subset_union_right
    have sub : routeCells q B p k ⊆ routeCells q B p (k+1) := by
      rw [cells_succ]; exact Finset.subset_union_left
    have tags' := TaggedOn.block (b := recordBits B p k) (a := p+1) tags rd
    rw [recordBits, ← Nat.add_assoc] at hi c
    rw [Nat.succ_mul (k+1)] at wide
    obtain ⟨s, body, done⟩ := digit_exact (by omega) hi hcount (by omega) one width c tags' rd
    have fr := body.frame.update ctrl 1
    have below := TaggedOn.low (b := recordBits B p k) (a := p+1) tags sub
    have saved := below.keep (v := s.update ctl 1) (by
      intro x hx
      have := mem_rg.mp hx
      exact fr _ (by simp only [digitWrites, Finset.mem_insert, mem_rg]; omega))
    have fit := digit_size (cut (p+1) (recordBits B p k) t).1 a
    obtain ⟨z, tail, last⟩ := ih (by omega) (by omega)
      ((fr 26 (by decide)).trans one) ((fr 202 (by decide)).trans width) done.control saved
    rw [record_step, digits_succ]
    exact ⟨z, Checked.more (r := 25) room ctrl c.count hcount body
      (tail.mono (Finset.Subset.refl _) sub), last⟩

#print axioms digits_exact

end CVPRelease.RouteTape
