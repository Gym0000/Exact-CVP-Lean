import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/-- Lower registers belong to inner loops. The output interval is exact,
including when one side of a product is empty. -/
def area (r p n : ℕ) : Finset ℕ :=
  (Finset.Ico 20 r ∪ {ctl}) ∪ rg p (2*n)

theorem area_mem {r p n a : ℕ} :
    a ∈ area r p n ↔ (20 ≤ a ∧ a < r ∨ a = 256) ∨ p ≤ a ∧ a < p + 2*n := by
  simp only [area, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, mem_rg]
  rfl

theorem area_ctl (r p n : ℕ) : ctl ∈ area r p n :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self ctl))

theorem area_read {r p n a : ℕ} {m z : Memory}
    (fr : SameOutside (area r p n) m z) (lo : r ≤ a) (nc : a ≠ 256) (hi : a < p) :
    z a = m a := fr a (by rw [area_mem]; omega)

theorem area_split (r p n l : ℕ) :
    area r p n ∪ area r (p + 2*n) l = area r p (n+l) := by
  ext a
  simp only [Finset.mem_union, area_mem]
  omega

/-- A stream returns register 20 at the first free word. -/
def Written {u : ℕ} (p : ℕ) (xs : List (Fin u × Fin u)) (z : Memory) : Prop :=
  z 20 = ((p + 2*xs.length : ℕ) : ℤ) ∧ PairsAt z p xs

theorem pairs_append {u p : ℕ} {xs ys : List (Fin u × Fin u)} {z : Memory}
    (l : PairsAt z p xs) (r : PairsAt z (p+2*xs.length) ys) :
    PairsAt z p (xs ++ ys) := by
  intro i
  simp only [List.get_eq_getElem]
  by_cases hi : i.val < xs.length
  · rw [List.getElem_append_left hi]
    exact l ⟨i.val, hi⟩
  · have bound : i.val < xs.length + ys.length := i.isLt.trans_eq List.length_append
    have sub : i.val - xs.length < ys.length := by omega
    rw [List.getElem_append_right (by omega : xs.length ≤ i.val),
      show p + 2*i.val = p + 2*xs.length + 2*(i.val-xs.length) by omega]
    exact r ⟨i.val-xs.length, sub⟩

theorem written_append {u p r : ℕ} {xs ys : List (Fin u × Fin u)} {m z : Memory}
    (small : r ≤ 256) (high : 256 < p) (l : PairsAt m p xs)
    (fr : SameOutside (area r (p+2*xs.length) ys.length) m z)
    (right : Written (p+2*xs.length) ys z) :
    Written p (xs ++ ys) z := by
  refine ⟨?_, pairs_append ?_ right.2⟩
  · rw [List.length_append, Nat.mul_add, ← Nat.add_assoc]
    exact right.1
  · intro i
    rw [area_read fr (a := p+2*i.val) (by omega) (by omega) (by omega),
        area_read fr (a := p+2*i.val+1) (by omega) (by omega) (by omega)]
    exact l i

theorem stop {u r p : ℕ} {w : Window} {m : Memory} {test : Fin 256} {body : Text}
    (room : 256 < w.hi) (zero : m test.val = 0) (ptr : m 20 = (p : ℤ)) :
    Runs w (.whilePos test body) m 3 (area r p 0) (Written (u := u) p []) := by
  have off : ¬0 < m test.val := by omega
  have wide : bits (m test.val) ≤ (w.env 0).width := by
    rw [zero]
    exact Nat.zero_le _
  refine ⟨_, 3, Steps.whileDone off room wide, le_rfl, ⟨?_, ?_⟩,
    (SameOutside.refl _ m).update (area_ctl ..) 1, prefixIn_whileDone off (area_ctl ..)⟩
  · simpa [Finsupp.update_apply, show (20 : ℕ) ≠ ctl by decide] using ptr
  · intro i
    exact Fin.elim0 i

/-- One successful test, an arbitrary returning body, the compiler back edge,
and a tail with its own cost. Only the unwritten suffix is writable by the tail. -/
theorem more {u r p n k j budget : ℕ} {w : Window} {m : Memory}
    {test : Fin 256} {body : Text} {xs ys : List (Fin u × Fin u)} {Q : Memory → Prop}
    (small : r ≤ 256) (high : 256 < p) (room : 256 < w.hi)
    (count : m test.val = (n : ℤ)) (pos : 0 < n) (size : n ≤ w.hi)
    (bill : k+3+j ≤ budget)
    (first : Runs w body m k (area r p xs.length) (fun z => Written p xs z ∧ Q z))
    (rest : ∀ z, SameOutside (area r p xs.length) m (z.update ctl 1) →
      Written p xs z → Q z →
      Runs w (.whilePos test body) (z.update ctl 1) j
        (area r (p+2*xs.length) ys.length) (Written (p+2*xs.length) ys)) :
    Runs w (.whilePos test body) m budget (area r p (xs ++ ys).length)
      (Written p (xs ++ ys)) := by
  have on : 0 < m test.val := by omega
  have wide : bits (m test.val) ≤ (w.env 0).width := by rw [count]; exact address_word size
  obtain ⟨z, a, path, ha, ⟨hz, hq⟩, fr, writes⟩ := first
  have fr' := fr.update (area_ctl ..) 1
  obtain ⟨v, b, tail, hb, hv, fv, wv⟩ := rest z fr' hz hq
  have saved : PairsAt (z.update ctl 1) p xs := by
    intro i
    have ne : p + 2*i.val ≠ ctl := by change p + 2*i.val ≠ 256; omega
    have ne' : p + 2*i.val + 1 ≠ ctl := by change p + 2*i.val + 1 ≠ 256; omega
    simpa [Finsupp.update_apply, ne, ne'] using hz.2 i
  rw [List.length_append, ← area_split]
  exact ⟨v, 1+a+2+b, Steps.whileMore on room wide path tail, by omega,
    written_append small high saved fv hv, fr'.union_trans fv,
    prefixIn_whileMore on (Finset.mem_union_left _ (area_ctl ..)) path
      (prefixIn_mono writes Finset.subset_union_left)
      (prefixIn_mono wv Finset.subset_union_right)⟩

/-- A small setup block followed by a loop that touches fewer registers. -/
theorem prepare {w : Window} {m : Memory} {t loop : Text} {a b k r s p n : ℕ}
    {Q post : Memory → Prop} {E : Finset ℕ}
    (setup : Runs w t m a E Q) (sub : E ⊆ area r p n)
    (small : s ≤ r) (bill : a+b ≤ k)
    (next : ∀ z, SameOutside E m z → Q z → Runs w loop z b (area s p n) post) :
    Runs w (.seq t loop) m k (area r p n) post := by
  apply (setup.seq next).mono _ bill (fun _ _ h => h)
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact sub h
  · rw [area_mem] at h ⊢
    omega

end Emit
end Pilot.B
