import ExactCVP.ReleaseQueryRAMCode

/-! # Read-only inputs, slot bounds and the caller frame -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

theorem mem_temps {a : ℕ} : a ∈ temps ↔ (20 ≤ a ∧ a < 200) ∨ a = 256 := by
  simp only [temps, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

theorem mem_scratch {a : ℕ} : a ∈ scratch ↔
    ((20 ≤ a ∧ a < 200) ∨ a = 256) ∨ (236 ≤ a ∧ a < 239) := by
  simp only [scratch, Finset.mem_union, mem_temps, mem_rg]

theorem mem_writes {a : ℕ} : a ∈ writes r m n ↔
    (((20 ≤ a ∧ a < 200) ∨ a = 256) ∨ (236 ≤ a ∧ a < 239)) ∨
    (r ≤ a ∧ a < r+count m n) := by
  simp only [writes, Finset.mem_union, mem_scratch, mem_rg]

theorem edge_sub : Edge.edgeWrites ⊆ temps := by
  intro a ha
  rw [Edge.mem_edgeWrites] at ha
  rw [mem_temps]
  omega

theorem temp_sub : temps ⊆ scratch := Finset.subset_union_left
theorem scratch_sub : scratch ⊆ writes r m n := Finset.subset_union_left
theorem ctrl_write : ctl ∈ writes r m n :=
  scratch_sub (temp_sub (mem_temps.mpr (.inr rfl)))

theorem wide (hw : width m n w ≤ W.width) : width m n w ≤ (W.env 0).width := by
  simp only [Window.env]
  omega

theorem acc_le : MatVec.sumWidth w n ≤ width m n w := by
  unfold MatVec.sumWidth width
  omega

def slot (r k : ℕ) := r+2+2*k

namespace Layout
variable (lay : Layout W p q r m n)
include lay

theorem room : 256 < W.hi := lay.leftHigh.trans_le ((Nat.le_add_right ..).trans lay.leftEnd)

theorem total : m*n ≤ W.hi := (Nat.le_add_left ..).trans lay.leftEnd
theorem cols : n ≤ W.hi := (Nat.le_mul_self n).trans ((Nat.le_add_left ..).trans lay.rightEnd)

theorem pair (i : Fin (m*n)) : 256 < slot r i.val ∧ slot r i.val + 1 < W.hi := by
  have := lay.destHigh
  have h := lay.destEnd
  unfold count at h
  unfold slot
  omega

theorem preserved (fr : SameOutside (writes r m n) s u) :
    (∀ a, 200 ≤ a → a < 236 → u a = s a) ∧
    (∀ a ∈ rg p (m*n), u a = s a) ∧ (∀ a ∈ rg q (n*n), u a = s a) := by
  have ho := lay.destHigh
  refine ⟨fun a lo hi => fr a (by rw [mem_writes]; omega), ?_, ?_⟩
  · intro a ha
    have hp := lay.leftHigh
    have free := Finset.disjoint_left.mp lay.leftFree ha
    rw [mem_rg] at ha free
    exact fr a (by rw [mem_writes]; omega)
  · intro a ha
    have hq := lay.rightHigh
    have free := Finset.disjoint_left.mp lay.rightFree ha
    rw [mem_rg] at ha free
    exact fr a (by rw [mem_writes]; omega)

theorem decoder (fr : SameOutside (writes r m n) s u) :
    ∀ a, 220 ≤ a → a ≤ 229 → u a = s a :=
  fun a lo hi => (lay.preserved fr).1 a (by omega) (by omega)

end Layout

theorem Input.keep (h : Input p q r e X D s) (lay : Layout W p q r m n)
    (fr : SameOutside (writes r m n) s u) : Input p q r e X D u := by
  obtain ⟨reg, left, right⟩ := lay.preserved fr
  exact ⟨⟨(reg 230 (by decide) (by decide)).trans h.args.rows,
    (reg 231 (by decide) (by decide)).trans h.args.cols,
    (reg 232 (by decide) (by decide)).trans h.args.left,
    (reg 233 (by decide) (by decide)).trans h.args.right,
    (reg 234 (by decide) (by decide)).trans h.args.dest,
    (reg 235 (by decide) (by decide)).trans h.args.denom⟩,
    fun i j => (left _ (Edge.row_mem p i j)).trans (h.left i j),
    fun i j => (right _ (Edge.row_mem q i j)).trans (h.right i j)⟩

/-- Resident words agree with the public row order for both inputs. -/
theorem input_iff : Input p q r e X D s ↔
    Args p q r m n e s ∧ WordsAt s p (Spec.rows X) ∧ WordsAt s q (Spec.rows D) :=
  ⟨fun h => ⟨h.args, Edge.tableAt_iff_words.mp h.left, Edge.tableAt_iff_words.mp h.right⟩,
   fun h => ⟨h.1, Edge.tableAt_iff_words.mpr h.2.1, Edge.tableAt_iff_words.mpr h.2.2⟩⟩

#print axioms Layout.preserved
#print axioms input_iff

end CVPRelease.QueryRAM
