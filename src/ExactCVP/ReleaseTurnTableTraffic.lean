import ExactCVP.ReleaseTurnTableTrace

/-! # All and only the stores, in increasing address order -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {X c Y h N f n : ℕ}

open GridRAM (stores transferFits)
open Edge (Log loopLog)
variable {R : ℕ → Request} {cost : ℕ}

theorem stores_append (a : ℕ) (xs ys : List ℤ) :
    stores a (xs ++ ys) = stores a xs ++ stores (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, stores, stores, List.cons_append, ih,
      show a+1+xs.length = a+(x::xs).length by simp; omega]

theorem quiet (t : ℕ) : (List.replicate t (none : Option Chunks.Access)).filterMap id = [] := by
  induction t with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.filterMap_cons]; exact ih

theorem loop_stores (j : ℕ) (hj : j ≤ n) :
    (loopLog (bodyLog f cost R) j hj).filterMap id =
      stores (f+3*(n-j)) (encode (((List.range n).map R).drop (n-j))) := by
  induction j with
  | zero => rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]; rfl
  | succ j ih =>
    have lt : n-(j+1) < ((List.range n).map R).length := by
      rw [List.length_map, List.length_range]; omega
    rw [loopLog, List.filterMap_append, List.filterMap_append, List.filterMap_append,
      ih (Nat.le_of_succ_le hj), bodyLog, roundLog, List.filterMap_append, List.filterMap_append,
      quiet, List.drop_eq_getElem_cons lt, List.getElem_map, List.getElem_range,
      show n-(j+1)+1 = n-j by omega, show f+3*(n-j) = f+3*(n-(j+1))+3 by omega]
    rfl

theorem pass_stores (f n cost : ℕ) (R : ℕ → Request) :
    (passLog f n cost R).filterMap id = stores f (encode ((List.range n).map R)) := by
  rw [passLog, loop_stores, Nat.sub_self, Nat.mul_zero, Nat.add_zero, List.drop_zero]

theorem trace_stores (X c Y h N f : ℕ) :
    (trace X c Y h N f).filterMap id = stores f (encode (requests X c Y h N)) := by
  rw [trace, requests_eq, List.append_assoc, encode_append, encode_append,
    stores_append, stores_append, encode_length, List.length_map, List.length_range]
  simp only [List.filterMap_append, quiet, pass_stores, List.nil_append, List.length_append, encode_length,
    List.length_map, List.length_range, List.length_singleton, Nat.add_assoc,
    List.append_assoc]
  rfl

theorem bounds (lim : Limits W X c Y h N) :
    ∀ r ∈ requests X c Y h N, r.kind ≤ W.hi ∧ r.x ≤ W.hi ∧ r.y ≤ W.hi := by
  intro r hr
  have room := lim.room
  have lx := lim.left
  have ly := lim.right
  rw [requests_eq, List.mem_append, List.mem_append, List.mem_singleton] at hr
  rcases hr with (directMem|rfl)|hotMem
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp directMem
    rw [List.mem_range] at hi
    simp only [direct]
    omega
  · simp [fallback]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hotMem
    obtain ⟨_, _, _, a, b⟩ := digits (List.mem_range.mp hi)
    simp only [hotAt, trial]
    omega

theorem words_fit (lim : Limits W X c Y h N) :
    ∀ z ∈ encode (requests X c Y h N), bits z ≤ W.hi.size := by
  intro z hz
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨tag, left, right⟩ := bounds lim r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact Nat.size_le_size tag
  · exact Nat.size_le_size left
  · exact Nat.size_le_size right

theorem trace_fit (lim : Limits W X c Y h N) :
    ∀ e ∈ (trace X c Y h N f).filterMap id, transferFits (W.env 57).width e := by
  rw [trace_stores]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rw [GridRAM.stores_length] at hi
  rw [GridRAM.stores_get _ hi]
  change bits _ ≤ _
  have high : addressBits W.hi ≤ (W.env 57).width := by
    have room := lim.room
    simp only [Window.env, max_eq_left (by omega : 57 ≤ W.hi)]
    omega
  exact (words_fit lim _ (List.getElem_mem hi)).trans high

#print axioms trace_stores
#print axioms trace_fit

end CVPRelease.TurnTable
