import ExactCVP.ReleaseTrimRAMAccess

/-! Projecting the physical log onto stores yields two dense lists. The
first is the provisional list of chronological occurrence IDs. The second
uses the checked count, hence vanishes on overflow. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

open ScoreRAM (stores stores_append loop_stores no_loop_stores)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

def idStores (c : Params) (is : List (Fin u)) : List (ℕ × ℤ) :=
  (is.zipIdx c.ids).map fun p => (p.2, (p.1.val : ℤ))

def rowStores (dst : ℕ) (Z : IntTable u n) (is : List (Fin u)) : List (ℕ × ℤ) :=
  List.ofFn fun i : Fin (is.length*n) => (dst+i.val, payload Z is i)

theorem no_stores (k : ℕ) : stores (List.replicate k none) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih

theorem minimum_stores (c : Params) (f : Fin u → ℤ) : stores (minimumLog c f) = [] := by
  unfold minimumLog
  split
  · rw [stores_append, stores_append, no_loop_stores (fun _ => rfl)]
    rfl
  · rfl

theorem id_step (c : Params) (f : Fin u → ℤ) (i : Fin u) :
    idStores c (seen c f i.val) ++ stores (roundLog c f i) =
      idStores c (seen c f (i.val+1)) := by
  rw [seen_step]
  by_cases ok : accept c f i = true
  · have put : stores (roundLog c f i) = [(c.ids+(seen c f i.val).length, (i.val : ℤ))] := by
      rw [roundLog, idEvent, ite_eq_left ok]
      rfl
    rw [put, ite_eq_left ok, idStores, idStores, List.zipIdx_append, List.map_append]
    simp [Nat.add_comm]
  · have skip : stores (roundLog c f i) = [] := by
      rw [roundLog, idEvent, ite_eq_right ok]
      rfl
    rw [skip, ite_eq_right ok, List.append_nil, List.append_nil]

theorem pending_stores (c : Params) (f : Fin u → ℤ) (k : ℕ) (hk : k ≤ u) :
    idStores c (seen c f (u-k)) ++
      stores (loopLog (fun i => roundLog c f i.rev) k hk) = idStores c (survivors c f) := by
  induction k with
  | zero =>
    change idStores c (survivors c f) ++ [] = _
    rw [List.append_nil]
  | succ k ih =>
    let i := (⟨k,hk⟩ : Fin u).rev
    have val : i.val = u-(k+1) := by simp [i, Fin.rev]
    have next : i.val+1 = u-k := by omega
    rw [loopLog, stores_append, stores_append, stores_append]
    change idStores c (seen c f (u-(k+1))) ++
      ([] ++ (stores (roundLog c f i) ++ ([] ++ _))) = _
    rw [List.nil_append, List.nil_append, ← List.append_assoc, ← val, id_step, next]
    exact ih (by omega)

theorem index_stores (c : Params) (f : Fin u → ℤ) :
    stores (indexLog c f) = idStores c (survivors c f) := by
  rw [indexLog, stores_append, minimum_stores, stores_append, no_stores,
    stores_append, no_stores, List.append_nil, List.nil_append, List.nil_append,
    scanLog, stores_append]
  have h := pending_stores c f u le_rfl
  rw [Nat.sub_self] at h
  exact h

theorem gather_stores (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u)) :
    stores (gatherLog c src dst Z is) = rowStores dst Z is := by
  rw [gatherLog, stores_append, loop_stores
    (fun i : Fin (is.length*n) => (dst+i.rev.val, payload Z is i.rev)) (fun _ => rfl)]
  change List.ofFn _ = List.ofFn _
  apply congrArg List.ofFn
  funext i
  have eq : (i.rev.castLE (le_refl (is.length*n))).rev = i := Fin.rev_rev i
  rw [eq]

theorem trim_stores (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n) :
    stores (trimLog c src dst f Z) =
      idStores c (survivors c f) ++ rowStores dst Z (selected c f) := by
  rw [trimLog, stores_append, index_stores, gather_stores]

#print axioms trim_stores
end CVPRelease.TrimRAM
