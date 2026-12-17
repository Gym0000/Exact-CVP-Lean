import ExactCVP.ReleaseMiddleWrite

/-! Emit once on a positive partner ID. The triple is appended at the old
count. No previous triple or lane is part of this write prefix. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

def emitWrites (p : Bases) (n : ℕ) := work ∪ rg (p.out+3*n) 3

theorem emit_sub : emitWrites p n ⊆ touch p u (n+1) :=
  Finset.union_subset work_touch ((rg_subset (by omega : p.out ≤ p.out+3*n)
    (by omega : p.out+3*n+3 ≤ p.out+3*(n+1))).trans Finset.subset_union_right)

theorem emit_exact (sp : Space w p u) (hn : n < u) (ptr : m 209 = (p.out : ℤ))
    (unit : m 23 = 1) (idx : m 20 = (i.val : ℤ)) (count : m 22 = (n : ℤ))
    (flag : m 25 = (b.toNat : ℤ)) (partner : m 29 = ((y.val+1 : ℕ) : ℤ))
    (off : m 28 = 0) :
    Exact w emit m 18 (emitWrites p n) (fun z => z 29 = 0 ∧ z 28 = 0 ∧
      z 22 = ((n+1 : ℕ) : ℤ) ∧ Triple z (p.out+3*n) (orient b i y)) := by
  have low := sp.outHigh
  have top := sp.outEnd
  have sub : rg 29 4 ⊆ work := by
    intro q hq
    rw [mem_work]
    have := mem_rg.mp hq
    omega
  refine (orderPair_exact sp.room sp.count unit idx flag partner).seq (j := 5+5)
    (sub.trans Finset.subset_union_left) ?_
  rintro v fv ⟨left,right⟩
  have ptr' := (fv _ (by simp)).trans ptr
  have unit' := (fv _ (by simp)).trans unit
  have count' := (fv _ (by simp)).trans count
  have sub' : ({22,24,29} : Finset ℕ) ⊆ work := by
    simp [Finset.insert_subset_iff, mem_work]
  refine (reserve_exact sp hn ptr' unit' count').seq (j := 5)
    (sub'.trans Finset.subset_union_left) ?_
  rintro z fz ⟨addr,num,zero⟩
  have unit'' := (fz _ (by simp)).trans unit'
  have trigger : z 20 = ((orient b i y).1.val : ℤ) := by
    rw [fz _ (by simp), fv _ (by simp), idx]
    cases b <;> rfl
  have put := storeHit_exact (by omega) (by omega) sp.count addr unit'' trigger
    ((fz _ (by simp)).trans left) ((fz _ (by simp)).trans right)
  refine put.mono ?_ ?_
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (mem_work.mpr (by decide)),
      Finset.subset_union_right⟩
  · intro r fr triple
    have keep (q : ℕ) (lo : 25 ≤ q ∨ q = 22) (hi : q ≤ 29) : r q = z q :=
      fr _ (by simp only [Finset.mem_insert, mem_rg]; omega)
    exact ⟨(keep _ (by decide) (by decide)).trans zero,
      (keep _ (by decide) (by decide)).trans
        ((fz _ (by simp)).trans ((fv _ (by simp)).trans off)),
      (keep _ (by decide) (by decide)).trans num, triple⟩

theorem Stored.emit {h : Hit u} (old : Stored p s hs m) (sp : Space w p u)
    (hn : hs.length < u) (fr : SameOutside (emitWrites p hs.length) m v)
    (num : v 22 = ((hs.length+1 : ℕ) : ℤ)) (last : Triple v (p.out+3*hs.length) h) :
    Stored p s (hs ++ [h]) v := by
  have low := sp.outHigh
  have high := sp.tmpHigh
  have sep := sp.regions
  unfold apart at sep
  refine ⟨?_, by simpa using num, Hits.append (old.hits.frame ?_) last⟩
  · intro x d
    have bounds := mem_rg.mp (slot_mem p x d)
    exact (fr _ (by simp only [emitWrites, Finset.mem_union, mem_work, mem_rg]; omega)).trans
      (old.cells x d)
  · intro q lo hi
    exact fr _ (by simp only [emitWrites, Finset.mem_union, mem_work, mem_rg]; omega)

theorem ctrl_touch : ctl ∈ touch p u n := work_touch (Finset.mem_insert_self ..)

/-- Absent partner costs just the exit. A present partner costs 21 more
instructions, including the transfer back to the now-zero guard. -/
theorem partner_exact {o : Option (Fin u)} (sp : Space w p u) (hn : hs.length < u)
    (old : Stored p s hs m) (ptr : m 209 = (p.out : ℤ)) (unit : m 23 = 1)
    (idx : m 20 = (i.val : ℤ)) (flag : m 25 = (b.toNat : ℤ))
    (partner : m 29 = (encode o : ℤ)) (off : m 28 = 0) :
    Exact w (.whilePos r[29] emit) m (3+21*(burst b i o).length)
      (touch p u (hs ++ burst b i o).length)
      (fun z => z 28 = 0 ∧ Stored p s (hs ++ burst b i o) z) := by
  cases o with
  | none =>
    simp only [burst, Option.toList_none, List.map_nil, List.append_nil]
    refine stop_exact sp.room ctrl_touch partner ?_
    exact ⟨by simp [show ctl = 256 from rfl, off], old.ctrl sp⟩
  | some y =>
    have on : 0 < m (r[29] : Fin 256).val := by
      change 0 < m 29
      rw [partner, encode]
      omega
    have wide : bits (m (r[29] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 29) ≤ _
      rw [partner]
      exact address_word ((encode_le _).trans sp.count)
    have put := emit_exact (y := y) sp hn ptr unit idx old.count flag partner off
    have path := put.mono (emit_sub (u := u))
      (next := fun z => z 29 = 0 ∧ z 28 = 0 ∧ Stored p s (hs ++ [orient b i y]) z)
      (by
        rintro v fr ⟨zero,zero',num,last⟩
        exact ⟨zero,zero',old.emit sp hn fr num last⟩)
    simp only [burst, Option.toList_some, List.map_cons, List.map_nil, List.length_append,
      List.length_cons, List.length_nil]
    refine once_exact sp.room ctrl_touch on wide path (fun _ h => h.1) ?_
    rintro v ⟨_,z,done⟩
    exact ⟨by simp [show ctl = 256 from rfl, z], done.ctrl sp⟩

end CVPRelease.Middle
