import ExactCVP.ReleaseOrderFrameBoundary
import ExactCVP.ReleaseOrderFrameRead

/-! # Signed inputs, the exclusive frontier, and conflicting aliases -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open LinftySVP.Algorithm (init)
open Spec (Coeff)

namespace Boundary

/-- Every word below 265 other than the entry pointer can be chosen by
the caller, including the retired link and temporaries. -/
noncomputable def dirty (word : ℕ → ℤ) : Memory :=
  (Finsupp.onFinset (Finset.range 265) (fun i => if i < 265 then word i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra h; simp [h] at hi)).update 129 265

theorem dirty_entry (word : ℕ → ℤ) : Entry 265 (dirty word) := by
  refine ⟨le_rfl, by simp [dirty], ?_⟩
  intro i hi
  rw [dirty, Finsupp.update_apply, ite_eq_right (by omega : i ≠ 129)]
  exact ite_eq_right (by omega : ¬ i < 265)

theorem dirty_get (word : ℕ → ℤ) (i : ℕ) (lo : i < 265) (ne : i ≠ 129) :
    dirty word i = word i := by
  rw [dirty, Finsupp.update_apply, ite_eq_right ne]
  exact ite_eq_left lo

/-- Concrete live entry at PC 3 with a negative quota and arbitrary old
scratch. The continuation is fetched only after all 164 instructions. -/
theorem signed (junk : ℕ → ℤ) (x y : Bool) :
    let word := fun i : ℕ => if i = 212 then (-37 : ℤ) else junk i
    let s := { init (dirty word) with pc := 3, time := 91 }
    let H := [.halt,.halt,.halt] ++ code x y ++ [.halt]
    ∃ t, Tested H x y s t ∧ t.pc = 167 ∧ H[t.pc]? = some .halt ∧
      t.mem 212 = -37 ∧ t.mem 281 = -37 ∧ t.mem 120 = junk 120 ∧
      readPair 1 t.mem = (answer x, answer y) := by
  intro word s H
  obtain ⟨t, h, tail, _⟩ := linked (s := s) [.halt,.halt,.halt] [.halt] x y rfl
    (dirty_entry word) rfl
  obtain ⟨a, b, c, d, j, _, _, _⟩ := h.mid
  have quota : s.mem 212 = -37 := dirty_get word 212 (by decide) (by decide)
  have reg : s.mem 120 = junk 120 := dirty_get word 120 (by decide) (by decide)
  refine ⟨t, h, h.next, tail, h.quota.trans quota, j.storage.finish.quota_cell.trans quota,
    (h.bank 120 (.inl ⟨by decide, by decide⟩)).trans reg, ?_⟩
  have stream := h.descriptors
  rw [readPair, h.addressReg, show (265 : ℤ).toNat = 265 from rfl,
    slot_decode stream.head, slot_decode stream.tail.head]
  cases x <;> cases y <;> rfl

/-- An empty row at the exclusive frontier can be shared by both orders.
This case does not require either order to grow the reservation. -/
theorem empty_rows {F : ℕ} {m a b c d t : Memory} {x y : Option (Coeff 0)}
    (h : History F (free F) (free F) 0 0 m a b c d t x y) :
    Delivered F (free F) 0 m b d t x y ∧
      ScoreFold.StreamAt (ScoreRAM.window (free F) 0 0 0) 0 t F (ScoreFold.attach t F [x,y]) := by
  have agree (p : ℕ) (s u : Memory) (z : Option (Coeff 0)) : Agrees p s u z :=
    fun _ _ i => Fin.elim0 i
  have out := h.deliver ⟨agree _ _ _ _, agree _ _ _ _, agree _ _ _ _⟩
  exact ⟨out, (out.score 0).1⟩

/-- The bare output contract can describe a zero coefficient stored right
at the first tag. Writing the required tag one would invalidate that row. -/
theorem collision (F : ℕ) (high : 265 ≤ F) (d : Memory) :
    ∃ b, GroupEngine.OutputRow 1 0 (free F) b (some (0 : Coeff 1)) ∧
      ¬ Compatible F b d (some (0 : Coeff 1)) none := by
  let b : Memory := ((0 : Memory).update 183 1).update 184 (F : ℤ)
  have tag : b 183 = 1 := by simp [b, Finsupp.update_apply]
  have ptr : b 184 = (F : ℤ) := by simp [b]
  refine ⟨b, ⟨tag, F, ptr, high, by unfold free; omega, ?_, ?_⟩, ?_⟩
  · intro i
    have a : F+i.val ≠ 184 := by omega
    have c : F+i.val ≠ 183 := by omega
    unfold b
    rw [Finsupp.update_apply, ite_eq_right a, Finsupp.update_apply, ite_eq_right c]
    rfl
  · intro i
    exact le_rfl
  · intro h
    have eq := (h.first _ rfl 0).1 (by rw [ptr, Int.toNat_natCast]; rfl)
    change b 183 = 0 at eq
    omega

#print axioms dirty_entry
#print axioms dirty_get
#print axioms signed
#print axioms empty_rows
#print axioms collision

end Boundary

end CVPRelease.OrderFrame
