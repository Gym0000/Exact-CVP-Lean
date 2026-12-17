import ExactCVP.ReleaseMoveInitPlaced

/-!
# Costs in binary input and placement widths

Only the draw pays for the large data words used in the residue computation.
The prologue is polynomial even in the bit lengths of the rank and height.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Program State run space bits)
open LinftySVP.Layered.Main (Window)

private theorem sum_size (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  have := Nat.size_le.mp (le_max_left x.size y.size)
  have := Nat.size_le.mp (le_max_right x.size y.size)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

theorem next_size (p n H : ℕ) :
    (next p n H).size ≤ p.size + 2*n.size + H.size + 12 := by
  have square : (n*n).size ≤ n.size + n.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.lt_size_self _).le
      (Nat.lt_size_self _) (Nat.two_pow_pos _)
  have := NetFront.length_size n H
  have := sum_size p (NetTape.length n H)
  have := sum_size (p + NetTape.length n H) n
  have := sum_size (p + NetTape.length n H + n) (n*n)
  unfold next q r
  omega

/-- A common bound for the largest data address and the absolute end PC. -/
def addressPoly (pb nb hb cb : ℕ) := pb + 2*nb + hb + cb + 12

theorem address_bound (p n H pc : ℕ) {L : ℕ} (hl : L ≤ pc+336) :
    (max (next p n H) L).size ≤ addressPoly p.size n.size H.size pc.size := by
  have := next_size p n H
  have := Nat.size_le_size hl
  have := sum_size pc 336
  have : (336 : ℕ).size = 9 := by decide
  unfold addressPoly
  rcases le_total (next p n H) L with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

def initTimePoly (pb nb hb cb : ℕ) :=
  let a := addressPoly pb nb hb cb
  (1 + 3*a + Nat.pow (a+3) 2) * (7*hb+19)

def initSpacePoly (pb nb hb cb : ℕ) :=
  10 * (2 * (addressPoly pb nb hb cb + 2) + 11)

theorem cost_bound (p n H pc : ℕ) :
    cost p n H pc ≤ initTimePoly p.size n.size H.size pc.size := by
  have h := address_bound p n H pc (L := pc+25) (by omega)
  have mono := TapeRAM.unitPrice_mono (L := 0) h
  simp only [TapeRAM.unitPrice, Nat.zero_add] at mono
  change TapeRAM.unitPrice 0 (max (next p n H) (pc+25)).size * ticks H ≤ _
  rw [TapeRAM.unitPrice, Nat.zero_add]
  exact Nat.mul_le_mul_right (ticks H) mono

/-- The draw is charged at the last PC of the combined fragment, independently
of any unused suffix of the caller. -/
def totalTicks (n H : ℕ) := ticks H + MoveDraw.ticks n H

def totalCost (p n H pc : ℕ) :=
  cost p n H pc + (window p n H).unit (pc+336) * MoveDraw.ticks n H

def drawTickPoly (n H : ℕ) :=
  8*(4*H + 17 + n*(H+17)) + 8 + (24*n*n + 22*n + 16*(n*(H+17)) + 85*H + 910)

def timePoly (pBits nBits hBits pcBits n H : ℕ) :=
  let a := addressPoly pBits nBits hBits pcBits
  let d := n*(H+17) + 3*(H+17) + 2
  initTimePoly pBits nBits hBits pcBits + (1 + 3*a + Nat.pow (d+a+3) 2) * drawTickPoly n H

theorem drawTicks_le (n H : ℕ) : MoveDraw.ticks n H ≤ drawTickPoly n H := by
  rw [MoveDraw.ticks, TapeRAM.tape_ticks]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (NetFront.length_le n H)) 8)
    (MovePlan.ticks_le ..)

theorem totalTicks_le (n H : ℕ) : totalTicks n H ≤ 7*H.size+19 + drawTickPoly n H :=
  Nat.add_le_add_left (drawTicks_le ..) _

theorem totalCost_le (p n H pc : ℕ) :
    totalCost p n H pc ≤ timePoly p.size n.size H.size pc.size n H := by
  have price := TapeRAM.unitPrice_mono (L := MovePlan.width n H) (address_bound p n H pc le_rfl)
  exact Nat.add_le_add (cost_bound ..) (Nat.mul_le_mul price (drawTicks_le ..))

theorem unit_mono (W : Window) {i j : ℕ} (h : i ≤ j) : W.unit i ≤ W.unit j :=
  TapeRAM.unitPrice_mono (L := W.width) (Nat.size_le_size (max_le_max le_rfl h))

variable {p n H : ℕ} {P : Program} {s z y : State}

namespace Execution

variable (g : Execution P s z p n H)
include g

/-- A dirty initial word either persists or has been replaced with a small word. -/
theorem changed {j : ℕ} (hj : j ≤ ticks H) (hy : y ∈ (run P j s).support) (a : ℕ) :
    y.mem a = s.mem a ∨ bits (y.mem a) ≤ 2 * width p n H s.pc + 1 := by
  obtain ⟨v,ops,tr⟩ := g.direct.trace g.toPlaced.returned
  rw [tr.path j hj, PMF.mem_support_pure_iff] at hy
  subst y
  induction j with
  | zero => rw [tr.start]; exact Or.inl rfl
  | succ j ih =>
    obtain ⟨_,i,fetch,ok,bound⟩ := g.direct j hj (v j) (tr.support (by omega))
    obtain rfl := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
    rw [tr.next j hj]
    rcases GaussRAM.written_bits ok bound (v j).pc a with same | small
    · exact (ih (by omega)).imp (fun h => same.trans h) (fun h => (congrArg bits same).trans_le h)
    · exact Or.inr small

theorem storage {j : ℕ} (hj : j ≤ ticks H) (hy : y ∈ (run P j s).support) :
    space y.mem ≤ space s.mem + initSpacePoly p.size n.size H.size s.pc.size := by
  have hw : width p n H s.pc ≤ addressPoly p.size n.size H.size s.pc.size + 2 :=
    Nat.add_le_add_right (address_bound p n H s.pc (by omega)) 2
  rw [initSpacePoly, ← show writes.card = 10 by decide]
  apply ExpLoop.space_changes (d := 2 * (addressPoly p.size n.size H.size s.pc.size + 2) + 1)
  intro a
  by_cases ha : a ∈ writes
  · rcases g.changed hj hy a with same | small
    · exact Or.inl same
    · refine Or.inr ⟨ha, ?_, by omega⟩
      rw [mem_writes] at ha
      exact Nat.size_le_size (show a ≤ 256 by omega)
  · exact Or.inl (g.toPlaced.during hj hy a ha)

/-- Prefix costs account for old sparse memory and the old peak separately.
There is no well-formedness assumption on the counters. -/
theorem polynomial {j : ℕ} (hj : j ≤ ticks H) (hy : y ∈ (run P j s).support) :
    y.time ≤ s.time + initTimePoly p.size n.size H.size s.pc.size ∧
    space y.mem ≤ space s.mem + initSpacePoly p.size n.size H.size s.pc.size ∧
    y.peak ≤ max s.peak (space s.mem + initSpacePoly p.size n.size H.size s.pc.size) := by
  refine ⟨?_,g.storage hj hy,?_⟩
  · obtain ⟨v,hv,tail⟩ := LinftySVP.Algorithm.run_support_extend P s y hj hy
    rw [g.toPlaced.returned, PMF.mem_support_pure_iff] at hv
    subst v
    exact (KernelRAM.elapsed tail).trans (g.time.trans (Nat.add_le_add_left (cost_bound ..) _))
  · obtain ⟨v,ops,tr⟩ := g.direct.trace g.toPlaced.returned
    rw [tr.path j hj, PMF.mem_support_pure_iff] at hy
    subst y
    induction j with
    | zero => rw [tr.start]; exact le_max_left ..
    | succ j ih =>
      have cur := g.storage hj (tr.support hj)
      rw [tr.next j hj] at cur ⊢
      exact max_le (ih (by omega)) (cur.trans (le_max_right ..))

end Execution

#print axioms initTimePoly
#print axioms timePoly
#print axioms cost_bound
#print axioms totalCost_le
#print axioms Execution.polynomial
end CVPRelease.MoveInit
