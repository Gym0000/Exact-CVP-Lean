import ExactCVP.ReleaseTrialTableIndex

/-! # Locating any copy, and reading its law through signed rational pointers -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff)
open TurnTable (Request Result direct fallback trial hotAt read)
open GridArgs (ratioAt)

variable {m n X Y a b N i j q k f : ℕ} {B : Basis m n} {c : Schedule} {v : Memory}

theorem read_slot (hk : k < (v 151).toNat) : (read v)[k]? = some (slot v k) := by
  rw [TurnTable.read,List.getElem?_eq_getElem (by rw [List.length_map,List.length_range]; exact hk),
    List.getElem_map,List.getElem_range]
  rfl

theorem direct_at (out : Result X a Y b N f v) (hi : i < a) :
    i < (v 151).toNat ∧ slot v i = direct X i := by
  have hk : i < (v 151).toNat := by rw [out.length,Int.toNat_natCast,TurnTable.count]; omega
  have eq := read_slot hk
  rw [out.read_eq,TurnTable.requests,List.getElem?_append_left (by simpa),
    List.getElem?_eq_getElem (by simpa),List.getElem_map,List.getElem_range] at eq
  exact ⟨hk,(Option.some.inj eq).symm⟩

theorem zero_at (out : Result X a Y b N f v) :
    a < (v 151).toNat ∧ slot v a = fallback := by
  have hk : a < (v 151).toNat := by rw [out.length,Int.toNat_natCast,TurnTable.count]; omega
  have eq := read_slot hk
  rw [out.read_eq,TurnTable.requests,List.getElem?_append_right (by simp),
    List.length_map,List.length_range,Nat.sub_self,List.getElem?_cons_zero] at eq
  exact ⟨hk,(Option.some.inj eq).symm⟩

theorem hot_at (out : Result X a Y b N f v) (hk : k < a*b*N) :
    a+1+k < (v 151).toNat ∧ slot v (a+1+k) = hotAt X Y b N k := by
  have lim : a+1+k < (v 151).toNat := by
    rw [out.length,Int.toNat_natCast,TurnTable.count]; omega
  have eq := read_slot lim
  rw [out.read_eq,TurnTable.requests_eq,List.getElem?_append_right (by simp),
    List.length_append,List.length_map,List.length_range,List.length_singleton,Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simpa),List.getElem_map,List.getElem_range] at eq
  exact ⟨lim,(Option.some.inj eq).symm⟩

/-- The copy index varies fastest, followed by the hot and then cold
indices. This formula uses no search by rational value. -/
theorem copy_at (out : Result X a Y b N f v) (hi : i < a) (hj : j < b) (hq : q < N) :
    let k := a+1+((i*b+j)*N+q)
    k < (v 151).toNat ∧ slot v k = trial X Y i j := by
  have product {x y w z : ℕ} (h : x < y) (g : w < z) : x*z+w < y*z :=
    (Nat.add_lt_add_left g _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right z h)
  have r := hot_at out (product (product hi hj) hq)
  have e : hotAt X Y b N ((i*b+j)*N+q) = trial X Y i j := by
    rw [hotAt,Nat.mul_comm _ N,Nat.mul_add_div (by omega : 0 < N),Nat.div_eq_of_lt hq,
      Nat.add_zero,Nat.mul_comm i,Nat.mul_add_div (by omega : 0 < b),Nat.div_eq_of_lt hj,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  exact ⟨r.1,r.2.trans e⟩

theorem Valid.interpret {r : Request} (valid : Valid v k r) {α : Type*}
    (D : ℚ → α) (H : ℚ → ℚ → α) (z : α) :
    TurnTable.interpret v (D ∘ GridSolve.decode)
      (fun p u => H (GridSolve.decode p) (GridSolve.decode u)) z r =
      if r.kind = 1 then D (ratioAt v r.x)
      else if r.kind = 2 then H (ratioAt v r.x) (ratioAt v r.y) else z := by
  unfold TurnTable.interpret
  rcases valid with ⟨_,eq,cold⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,_,_,_,eq,cold,hot⟩
  · have tag : r.kind = 1 := by rw [eq]; rfl
    rw [ite_eq_left tag,ite_eq_left tag,Function.comp_apply,cold.decode,cold.value]
  · rw [eq]; rfl
  · have tag : r.kind = 2 := by rw [eq]; rfl
    simp only [tag,show (2:ℕ) ≠ 1 by decide, ↓reduceIte,cold.decode,cold.value,hot.decode,hot.value]

/-- One action, reading the fractions directly by their signed pointers.
In particular the fallback does not need a fraction at address zero. -/
noncomputable def dispatch (B : Basis m n) (t : Fin m → ℚ) (v : Memory)
    (search : Warm.Search n PMF) (r : Request) : PMF (Coeff n) :=
  if r.kind = 1 then GridArgs.directCall B t RecPlan.fair v (ratioAt v r.x)
  else if r.kind = 2 then GridArgs.hotTrial B t RecPlan.fair v search
    (GridArgs.margin v (ratioAt v r.x)) (ratioAt v r.y)
  else PMF.pure 0

theorem Image.action_at (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF)
    (hk : k < (v 151).toNat) :
    (actions B t v search)[k]? = some (dispatch B t v search (slot v k)) := by
  rw [actions,TurnTable.actions,TurnTable.decode,List.getElem?_map,read_slot hk,Option.map_some]
  exact congrArg some ((h.valid hk).interpret (GridArgs.directCall B t RecPlan.fair v)
    (fun p => GridArgs.hotTrial B t RecPlan.fair v search (GridArgs.margin v p)) (PMF.pure 0))

theorem Image.zero_action (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    (actions B t v search)[(coldPairs B c).length]? = some (PMF.pure 0) := by
  rw [h.action_at t search (zero_at h.out).1,(zero_at h.out).2]
  rfl

theorem Image.hot_action (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF)
    (hi : i < (coldPairs B c).length) (hj : j < (hotPairs B c).length) (hq : q < copies c n) :
    let k := (coldPairs B c).length+1+((i*(hotPairs B c).length+j)*copies c n+q)
    (actions B t v search)[k]? = some (GridArgs.hotTrial B t RecPlan.fair v search
      (GridArgs.margin v ((Positions.firstList v)[i]'(h.cold_reference hi).index))
      ((Positions.secondList v)[j]'(h.hot_reference hj).index)) := by
  obtain ⟨hk,eq⟩ := copy_at h.out hi hj hq
  dsimp only
  rw [h.action_at t search hk,eq,← (h.cold_reference hi).value,← (h.hot_reference hj).value]
  rfl

theorem Image.direct_action (h : Image B c X v) (t : Fin m → ℚ) (search : Warm.Search n PMF)
    (hi : i < (coldPairs B c).length) :
    (actions B t v search)[i]? = some (GridArgs.directCall B t RecPlan.fair v
      ((Positions.firstList v)[i]'(h.cold_reference hi).index)) := by
  obtain ⟨hk,eq⟩ := direct_at h.out hi
  rw [h.action_at t search hk,eq,← (h.cold_reference hi).value]
  rfl

#print axioms direct_at
#print axioms zero_at
#print axioms hot_at
#print axioms copy_at
#print axioms dispatch
#print axioms Image.action_at
#print axioms Image.zero_action
#print axioms Image.hot_action
#print axioms Image.direct_action
end CVPRelease.TrialTable
