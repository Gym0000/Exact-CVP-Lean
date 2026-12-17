import ExactCVP.ReleasePickLoopBoundary

/-! # Realizing strided inputs without initializing workspace -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- Place an arbitrary finite family of words. All other locations keep
their initial contents, including gaps between successive addresses. -/
private theorem put (dirty : Memory) (ix : Fin m → ℕ) (x : Fin m → ℤ)
    (inj : Function.Injective ix) :
    ∃ u : Memory, (∀ r, u (ix r) = x r) ∧
      ∀ t, (∀ r, t ≠ ix r) → u t = dirty t := by
  induction m with
  | zero => exact ⟨dirty, fun r => r.elim0, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨v, data, fr⟩ := ih (fun r => ix r.succ) (fun r => x r.succ)
      (fun _ _ h => Fin.succ_injective _ (inj h))
    refine ⟨v.update (ix 0) (x 0), ?_, ?_⟩
    · intro r
      cases r using Fin.cases with
      | zero => simp
      | succ r =>
        have ne : ix r.succ ≠ ix 0 := fun e => Fin.succ_ne_zero _ (inj e)
        rw [Finsupp.update_apply, ite_eq_right ne]
        exact data r
    · intro t ht
      rw [Finsupp.update_apply, ite_eq_right (ht 0)]
      exact fr _ (fun r => ht r.succ)

private theorem contiguous (dirty : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u base xs ∧ ∀ t, t < base ∨ base+xs.length ≤ t → u t = dirty t := by
  obtain ⟨v, data, f⟩ := put dirty (fun r : Fin xs.length => base+r.val) xs.get
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  exact ⟨v, data, fun t ht => f t fun r => by omega⟩

def strided (base stride m : ℕ) : Arrays := ⟨base, stride, base+m*stride, 1⟩

theorem strided_apart {base : ℕ} (high : 256 < base) (stride m : ℕ) :
    Apart (strided base stride m) m writes :=
  separated high (high.trans_le (Nat.le_add_right ..)) _

/-- Any represented data can be installed with positive numerator stride
and consecutive denominators. Neither the control cell nor 206–207 nor
any of the result or arithmetic registers need to be cleared. -/
theorem strided_input {base stride : ℕ} (high : 256 < base) (pos : 0 < stride)
    (a : Fin m → Fraction) (p : Fraction) (n : ℕ) (dirty : Memory) :
    ∃ u, Source a (strided base stride m) p n u ∧ (∀ r ∈ writes, u r = dirty r) := by
  let d := strided base stride m
  have inject : Function.Injective (fun r : Fin m => d.num r.val) := by
    intro r t h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel h))
  obtain ⟨v, nums, f⟩ := put dirty (fun r : Fin m => d.num r.val) (fun r => (a r).num) inject
  obtain ⟨w, dens, g⟩ := put v (fun r : Fin m => d.den r.val) (fun r => (a r).den) (by
    intro r t h
    simp only [Arrays.den, d, strided, Nat.mul_one, Nat.add_right_inj] at h
    exact Fin.ext h)
  let desc : List ℤ := [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n]
  obtain ⟨x, hdr, h⟩ := contiguous w 200 desc
  obtain ⟨u, scale, k⟩ := contiguous x 208 [p.num, p.den]
  have skip (r : ℕ) (hr : 256 < r) : u r = w r := by
    rw [k r (by change _ ∨ 208+2 ≤ r; omega)]
    exact h r (by change _ ∨ 200+6 ≤ r; omega)
  have hdr' : WordsAt u 200 desc := by
    intro r
    rw [k _ (Or.inl (by have : r.val < 6 := r.isLt; omega))]
    exact hdr r
  have src := source_of_header (d := d) (m := m) (n := n) (p := p) hdr' scale
  have values : view u d m = a := by
    funext r
    have num : u (d.num r.val) = (a r).num := by
      rw [skip _ (by simp only [d, strided, Arrays.num]; omega), g _ _]
      · exact nums r
      · intro t
        have := Nat.mul_lt_mul_of_pos_right r.isLt pos
        simp only [d, strided, Arrays.num, Arrays.den]
        omega
    have den : u (d.den r.val) = (a r).den := by
      rw [skip _ (by simp only [d, strided, Arrays.den]; omega)]
      exact dens r
    rw [view, num, den]
  rw [values] at src
  refine ⟨u, src, ?_⟩
  intro r hit
  rw [mem_writes] at hit
  rw [k _ (by change _ ∨ 208+2 ≤ r; omega), h _ (by change _ ∨ 200+6 ≤ r; omega)]
  rw [g _ (by intro t; simp only [d, strided, Arrays.den]; omega)]
  exact f _ (by intro t; simp only [d, strided, Arrays.num]; omega)

#print axioms strided
#print axioms strided_input

end CVPRelease.PickLoop
