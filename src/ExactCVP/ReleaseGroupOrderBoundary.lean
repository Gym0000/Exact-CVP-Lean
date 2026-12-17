import ExactCVP.ReleaseGroupOrderBounds
import ExactCVP.ReleaseStableLastBoundary

/-! # Boundary executions from arbitrary workspace contents -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

/-- Even with no records the runtime radix loop and sweep exits are paid. -/
theorem empty_run {g : Fin 0 → ℕ} (lay : Layout w src dst tab stop out 0 b)
    (input : Input m src dst tab stop out b g) :
    Runs w groupOrder m (27*b+31) (writes dst tab stop out 0 0)
      (fun v => Result src dst tab stop out b g v ∧ v 22 = 0 ∧ ∀ j, 256 < j → v j = m j) := by
  have run := groupOrder_run lay (fun i => Fin.elim0 i) input
  rw [StableLast.lastIDs_empty,show ticks 0 b = 27*b+31 by simp [ticks,Nat.mul_comm]] at run
  apply run.result
  intro v fr h
  refine ⟨h, by simpa using h.buffer.count, ?_⟩
  intro j hj
  exact fr j (by rw [mem_writes]; simp only [List.length_nil]; omega)

/-- One class at any width, including a singleton. All original IDs survive
in their natural order. No output word past the first pair is touched. -/
theorem constant_run {g : Fin (u+1) → ℕ} {c : ℕ}
    (lay : Layout w src dst tab stop out (u+1) b) (bound : ∀ i, g i < 2^b)
    (same : ∀ i, g i = c) (input : Input m src dst tab stop out b g) :
    Runs w groupOrder m (ticks (u+1) b) (writes dst tab stop out (u+1) 1)
      (fun v => Result src dst tab stop out b g v ∧ v 22 = 1 ∧
        WordsAt v dst (Radix.encode (List.finRange (u+1))) ∧
        v out = 0 ∧ v (out+1) = ((u+1 : ℕ) : ℤ) ∧
        ∀ j, 2 ≤ j → j < 2*(u+1) → v (out+j) = m (out+j)) := by
  have order := StableLast.lastIDs_constant (g := g) (fun i => (same i).trans (same _).symm)
  have run := groupOrder_run lay bound input
  rw [order] at run
  apply run.result
  intro v fr h
  have ids := h.slots.original_slice (Fin.last u)
  have num := h.buffer.count
  have pairs := h.buffer.pairs
  rw [order] at num pairs
  have start := Slots.constant_home same
  have size := Slots.constant_multiplicity same
  have last := pairs 0 (by simp)
  simp [PairAt,descriptor,start,same,size] at last
  exact ⟨h,by simpa using num,by simpa [start,Pilot.B.ids,same] using ids,
    last.1,by simpa using last.2,fun _ lo hi => unused lay fr lo hi⟩

theorem zeroBits_run {g : Fin (u+1) → ℕ}
    (lay : Layout w src dst tab stop out (u+1) 0) (bound : ∀ i, g i < 2^0)
    (input : Input m src dst tab stop out 0 g) :
    Runs w groupOrder m (63*(u+1)+31) (writes dst tab stop out (u+1) 1)
      (fun v => Result src dst tab stop out 0 g v ∧ v 22 = 1 ∧
        WordsAt v dst (Radix.encode (List.finRange (u+1))) ∧
        v out = 0 ∧ v (out+1) = ((u+1 : ℕ) : ℤ)) := by
  have same : ∀ i, g i = 0 := by intro i; have := bound i; omega
  rw [show 63*(u+1)+31 = ticks (u+1) 0 by simp [ticks]]
  apply (constant_run lay bound same input).result
  exact fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Maximal output occupancy, including the final two reserved cells. -/
theorem injective_run (lay : Layout w src dst tab stop out u b) (bound : ∀ i, f i < 2^b)
    (inj : Function.Injective f) (input : Input m src dst tab stop out b f) :
    Runs w groupOrder m (ticks u b) (writes dst tab stop out u u)
      (fun v => Result src dst tab stop out b f v ∧ v 22 = (u : ℤ) ∧
        ∀ i, v (out+2*i.val) = (home f i : ℤ) ∧ v (out+2*i.val+1) = 1) := by
  have order := StableLast.lastIDs_injective inj
  have run := groupOrder_run lay bound input
  rw [order,List.length_finRange] at run
  apply run.result
  intro v _ h
  have pairs := h.pair
  rw [order] at pairs
  refine ⟨h,by simpa [order] using h.buffer.count,?_⟩
  intro i
  have hk : i.val < (List.finRange u).length := by simp
  have eq : (List.finRange u)[i.val] = i := by simp
  simpa only [eq, Slots.distinct_multiplicity inj, Int.natCast_one] using pairs i.val hk

namespace Boundary

open StableLast.Boundary (sample install sample_input sample_order)

theorem empty_at_limit (input : Input m 258 258 258 258 258 0 Fin.elim0) :
    Runs (meter 258 0 0) groupOrder m 31 (writes 258 258 258 258 0 0)
      (fun v => v 22 = 0 ∧ v 258 = m 258) := by
  have lay : Layout (meter 258 0 0) 258 258 258 258 258 0 0 :=
    Layout.adjacent (src := 258) (u := 0) (by decide) (by decide) (meter_width ..)
  apply (empty_run lay input).result
  exact fun _ _ h => ⟨h.2.1,h.2.2 258 (by decide)⟩

/-- The keys 7, 4, 1, 4, 3, 1, 2, 3 have final IDs 0, 3, 5, 6, 7.
Their final order differs both from key order and from first occurrence. -/
theorem sample_descriptors :
    descriptors sample = [(7,1),(5,2),(0,2),(2,1),(3,2)] := by decide

theorem sample_sorted :
    Radix.passes sample (List.finRange 8) 3 = [2,5,6,4,7,1,3,0] := by decide

theorem sample_layout : Layout (meter 306 8 3) 266 274 258 282 290 8 3 :=
  ⟨⟨⟨by decide,by decide⟩,
    ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,Or.inr (by decide)⟩,
    Or.inl (by decide),Or.inr (by decide),meter_width ..⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),
    Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide)⟩

/-- Supply only the seven argument cells and eight keys over an arbitrary
background. The output has six unused words up to the window endpoint. -/
theorem sample_run (m : Memory) :
    let a := (((install m).update 204 290).update 207 258).update 208 282
    Runs (meter 306 8 3) groupOrder a 2176 (writes 274 258 282 290 8 5)
      (fun v => v 22 = 5 ∧ WordsAt v 274 [2,5,6,4,7,1,3,0] ∧
        WordsAt v 290 [7,1,5,2,0,2,2,1,3,2] ∧
        ∀ j, 10 ≤ j → j < 16 → v (290+j) = m (290+j)) := by
  let a := (((install m).update 204 290).update 207 258).update 208 282
  have data := sample_input m
  have input : Input a 266 274 258 282 290 3 sample := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [a,Finsupp.update_apply,data.args.source]
    · simp [a,Finsupp.update_apply,data.args.stream]
    · simp [a,Finsupp.update_apply,data.args.rows]
    · simp [a,Finsupp.update_apply]
    · simp [a,Finsupp.update_apply,data.count]
    · simp [a,Finsupp.update_apply]
    · simp [a,Finsupp.update_apply]
    · intro i
      have ne (j : ℕ) (hj : j ≤ 208) : 266+i.val ≠ j := by omega
      simp [a,Finsupp.update_apply,ne,data.keys i]
  have bound : ∀ i, sample i < 2^3 := by decide
  have run := groupOrder_run sample_layout bound input
  rw [sample_order] at run
  apply run.result
  intro v fr h
  obtain ⟨count,ids,pairs⟩ := h.words
  rw [sample_order] at count
  rw [sample_sorted] at ids
  rw [sample_descriptors] at pairs
  refine ⟨count,ids,pairs,?_⟩
  intro j lo hi
  apply (unused sample_layout fr lo hi).trans
  have ne (k : ℕ) (hk : k ≤ 273) : 290+j ≠ k := by omega
  simp [a,install,Finsupp.update_apply,ne]

end Boundary

#print axioms empty_run
#print axioms constant_run
#print axioms zeroBits_run
#print axioms injective_run
#print axioms Boundary.empty_at_limit
#print axioms Boundary.sample_run

end CVPRelease.GroupOrder
