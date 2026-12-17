import ExactCVP.ReleaseLayerJoinLayout

/-! # Eliminating the arena ceiling from the charge of consecutive layouts -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm renaming State → CPU, Program → Image, addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)
open ScalarBounds (size_add size_mul)

private theorem initial_size (a : Table) :
    (258 + 15*a.d*a.m + a.n).size ≤ 2*a.n+11 := by
  have d : 15*a.d ≤ a.n := Nat.le_add_right ..
  have m : a.m ≤ a.n := Nat.le_add_left ..
  have mat := size_mul ((Setup.size_self _).trans d) ((Setup.size_self _).trans m)
  have base : Nat.size 258 ≤ 9 := Nat.size_le.mpr (by decide)
  apply size_add
  · apply size_add <;> omega
  · exact (Setup.size_self _).trans (by omega)

private theorem pc_size (pc : ℕ) {n : ℕ} (short : n < 512) :
    (pc+n).size ≤ pc.size+10 := by
  have digits : n.size ≤ 9 := Nat.size_le.mpr short
  apply size_add <;> omega

/-- No numerical dependence on u hidden inside the price. -/
theorem middle_address (a : Table) (N pc : ℕ) :
    addrBits (max (window a N a.u (2*a.u)).hi (pc+430)) ≤
      a.u.size + 2*a.n + pc.size + 12 := by
  have hdr := initial_size a
  have rowsSize := size_mul (le_refl a.u.size) (Setup.size_self (2*a.n+11))
  have hi : (window a N a.u (2*a.u)).hi.size ≤ a.u.size + 2*a.n + 12 := by
    rw [middle_cells]
    apply size_add <;> omega
  have code := pc_size pc (n := 430) (by decide)
  rcases le_total (window a N a.u (2*a.u)).hi (pc+430) with lt | lt
  · rw [max_eq_right lt]
    exact code.trans (by omega)
  · rw [max_eq_left lt]
    exact hi.trans (by omega)

theorem root_address (a : Table) (N B pc : ℕ) :
    addrBits (max (window a N B (4*a.u)).hi (pc+438)) ≤
      a.u.size + B.size + 2*a.n + pc.size + 13 := by
  have hdr := initial_size a
  have rowsSize := size_mul (le_refl a.u.size) (Setup.size_self (a.n+9))
  have out := size_mul (le_refl B.size) (Setup.size_self (a.n+4))
  have hi : (window a N B (4*a.u)).hi.size ≤ a.u.size + B.size + 2*a.n + 13 := by
    rw [root_cells]
    apply size_add
    · apply size_add <;> omega
    · omega
  have code := pc_size pc (n := 438) (by decide)
  rcases le_total (window a N B (4*a.u)).hi (pc+438) with lt | lt
  · rw [max_eq_right lt]
    exact code.trans (by omega)
  · rw [max_eq_left lt]
    exact hi.trans (by omega)

theorem timeRate_mono {n j x l i g A C : ℕ} (le : A ≤ C) :
    timeRate n j x l i g A ≤ timeRate n j x l i g C := by
  unfold timeRate unitBound operandBound
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

variable {P : Image} {s z : CPU} {a : Table} {N B k x l : ℕ} {xs : List (Fin a.u)}

theorem compact_middle_time
    (r : MiddlePhysical (window a N a.u (2*a.u)) P s (compact a) (buffers a a.u (2*a.u)) N xs z k)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    z.time ≤ s.time + (a.u+1)*timeRate a.n a.j x l a.u.size (2*N).size
      (a.u.size + 2*a.n + s.pc.size + 12) :=
  (r.time_bound hx hr).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (timeRate_mono (middle_address a N s.pc))) _)

theorem compact_root_time
    (r : RootPhysical (window a N B (4*a.u)) P s (compact a) (buffers a B (4*a.u)) N B xs z k)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    z.time ≤ s.time + (a.u+B+1)*timeRate a.n a.j x l a.u.size (2*N).size
      (a.u.size + B.size + 2*a.n + s.pc.size + 13) :=
  (r.time_bound hx hr).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (timeRate_mono (root_address a N B s.pc))) _)

end CVPRelease.LayerJoin
