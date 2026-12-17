import ExactCVP.ReleaseTurnTableCode

/-! # Row-major order including the copy digit -/

namespace CVPRelease.TurnTable

theorem range_product (a b : ℕ) :
    List.range (a*b) = (List.range a).flatMap fun i =>
      (List.range b).map fun j => i*b+j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem copies_eq (X Y h N p : ℕ) :
    ((List.range N).map fun r => hotAt X Y h N (p*N+r)) =
      List.replicate N (trial X Y (p/h) (p%h)) := by
  have eq : (List.range N).map (fun _ => trial X Y (p/h) (p%h)) = _ :=
    List.map_const'
  rw [List.length_range] at eq
  rw [← eq]
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [hotAt, Nat.mul_comm p, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr,
    Nat.add_zero]

theorem hot_order (X c Y h N : ℕ) :
    (List.range (c*h*N)).map (hotAt X Y h N) =
      (List.range c).flatMap fun i =>
        (List.range h).flatMap fun j => List.replicate N (trial X Y i j) := by
  rw [range_product (c*h), List.map_flatMap]
  simp only [List.map_map, Function.comp_def, copies_eq]
  rw [range_product c, List.flatMap_assoc]
  congr 1
  funext i
  rw [List.flatMap_map]
  have eq : (List.range h).map (fun j => List.replicate N
        (trial X Y ((i*h+j)/h) ((i*h+j)%h))) =
      (List.range h).map (fun j => List.replicate N (trial X Y i j)) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [Nat.mul_comm i, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact congrArg List.flatten eq

theorem requests_eq (X c Y h N : ℕ) :
    requests X c Y h N =
      ((List.range c).map (direct X) ++ [fallback]) ++
        (List.range (c*h*N)).map (hotAt X Y h N) := by
  rw [hot_order, List.append_assoc]
  rfl

theorem requests_length (X c Y h N : ℕ) : (requests X c Y h N).length = count c h N := by
  simp [requests_eq, count]
  omega

theorem encoded_length (X c Y h N : ℕ) :
    (encode (requests X c Y h N)).length = 3*count c h N := by
  rw [encode_length, requests_length]

theorem no_cold (X Y h N : ℕ) : requests X 0 Y h N = [fallback] := by
  simp [requests]

theorem no_hot (X c Y N : ℕ) :
    requests X c Y 0 N = (List.range c).map (direct X) ++ [fallback] := by
  simp [requests_eq]

theorem no_copies (X c Y h : ℕ) :
    requests X c Y h 0 = (List.range c).map (direct X) ++ [fallback] ∧
    ticks c h 0 = 24+15*c := by
  simp [requests_eq, ticks_eq]

#print axioms hot_order
#print axioms requests_eq
#print axioms no_copies

end CVPRelease.TurnTable
