import ExactCVP.ReleaseShearRAMReduce

/-! # Two indirect stores, with exact targets and a threaded output cursor -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CenterRAM (slot Reduced)
variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

def PairAt (a : ℕ) (q : ℚ) (m : Memory) : Prop :=
  m a = q.num ∧ m (a+1) = (q.den : ℤ)

def putWrites (a : ℕ) := ({61} : Finset ℕ) ∪ rg a 2

@[simp] theorem mem_put {a l : ℕ} :
    l ∈ putWrites a ↔ l = 61 ∨ a ≤ l ∧ l < a+2 := by
  simp only [putWrites, Finset.mem_union, Finset.mem_singleton, mem_rg]

theorem put_sub {a dst len : ℕ} (lo : dst ≤ a) (hi : a+2 ≤ dst+len) :
    putWrites a ⊆ footprint 70 dst len := by
  intro l hl
  rw [mem_put] at hl
  rw [mem_footprint]
  omega

theorem put_run {a h : ℕ} {q : ℚ} (lo : 257 < a) (top : a+2 ≤ W.hi)
    (wide : h ≤ (W.env 0).width) (ptr : m 61 = (a : ℤ)) (one : m 64 = 1)
    (out : Reduced q h m) :
    Runs W (block putOps) m 4 (putWrites a) (fun u =>
      PairAt a q u ∧ u 61 = ((a+2 : ℕ) : ℤ)) := by
  have pa : ((a : ℤ) + 1).toNat = a+1 := by omega
  have sep : ∀ {i : ℕ}, i ≤ 65 → i ≠ a := by intro i hi; omega
  have sep' : ∀ {i : ℕ}, i ≤ 65 → i ≠ a+1 := by intro i hi; omega
  have wr : writesIn (putWrites a) putOps m := by
    simp (disch := decide) [putOps, writesIn, writeAddress, Named.Op.lower, eval,
      Finsupp.update_apply, ptr, one, pa, sep]
  refine Runs.block putOps ?_ wr ⟨⟨?_, ?_⟩, ?_⟩
  · have base := address_word (w := W) (show a ≤ W.hi by omega)
    have next := address_word (w := W) (show a+1 ≤ W.hi by omega)
    have unit : 1 ≤ (W.env 0).width := by simp [Window.env]
    have wn := out.numBits.trans wide
    have wd := out.denBits.trans wide
    simp at base next
    simp (disch := decide) [putOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, one, sep, sep', pa]
    omega
  all_goals simp (disch := decide) [putOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ptr, one, sep, sep', pa, show a ≠ 61 by omega, show a+1 ≠ 61 by omega, out.num, out.den]
  omega

theorem put_keeps {a : ℕ} (d : Live p x m) (b : Layout W n p)
    (lo : p.dst ≤ a) (hi : a+2 ≤ p.dst+rowLen n) (fr : SameOutside (putWrites a) m u) :
    Live p x u := by
  have := b.dst
  exact ⟨d.toActive.frame b (fr.mono (put_sub lo hi)),
    (fr _ (by rw [mem_put]; omega)).trans d.den,
    (fr _ (by rw [mem_put]; omega)).trans d.one,
    (fr _ (by rw [mem_put]; omega)).trans d.zero⟩

theorem PairAt.frame {a : ℕ} {q : ℚ} (d : PairAt a q m)
    (f : ∀ i, a ≤ i → i < a+2 → u i = m i) : PairAt a q u :=
  ⟨(f _ le_rfl (by omega)).trans d.1, (f _ (by omega) (by omega)).trans d.2⟩

/-- The first pair and precisely the already completed columns. -/
structure Filled (p : Pointers) (x : Row n) (k : ℕ) (m : Memory) : Prop where
  head : PairAt p.dst x.offset m
  entries : ∀ j : Fin n, j.val < k → PairAt (slot p.dst j.val) (x.coeff j) m

theorem Filled.frame {k : ℕ} (d : Filled p x k m)
    (f : ∀ a, p.dst ≤ a → a < slot p.dst k → u a = m a) : Filled p x k u := by
  refine ⟨d.head.frame ?_, fun j hj => (d.entries j hj).frame ?_⟩
  all_goals
    intro i lo hi
    apply f <;> unfold slot at * <;> omega

theorem Filled.next (j : Fin n) (h : 257 < p.dst) (d : Filled p x j.val m)
    (fr : SameOutside (putWrites (slot p.dst j.val)) m u)
    (pair : PairAt (slot p.dst j.val) (x.coeff j) u) : Filled p x (j.val+1) u := by
  have old : Filled p x j.val u := d.frame fun a lo hi => fr a (by rw [mem_put]; omega)
  refine ⟨old.head, fun i hi => ?_⟩
  by_cases eq : i.val = j.val
  · exact Fin.ext eq ▸ pair
  · exact old.entries i (by omega)

theorem Filled.words (d : Filled p x n m) : WordsAt m p.dst x.words :=
  CenterRAM.row_fields.mpr ⟨d.head.1,d.head.2,fun j => d.entries j j.isLt⟩

#print axioms put_run
#print axioms Filled.words
end CVPRelease.ShearRAM
