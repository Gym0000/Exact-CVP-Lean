import ExactCVP.ReleaseKernelRAMCode

/-! # ABI, address separation and specification of the integer change -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

/-- Source and destination may occur in either order. -/
structure Layout (W : Window) (p q n : ℕ) : Prop where
  srcHigh : 256 < p
  dstHigh : 256 < q
  srcEnd : p+n ≤ W.hi
  dstEnd : q+n*n ≤ W.hi
  free : Disjoint (rg p n) (rg q (n*n))

/-- Exactly four descriptors and the resident residues are required. -/
structure Input (p q : ℕ) (z : Residues n P) (s : Memory) : Prop where
  rank : s 210 = n
  modulus : s 221 = P
  source : s 225 = p
  dest : s 226 = q
  data : ∀ i : Fin n, s (p+i.val) = (z i).val

def scratch : Finset ℕ := insert 227 temps
def writes (q n : ℕ) : Finset ℕ := scratch ∪ rg q (n*n)

theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ a = 227 ∨ (20 ≤ a ∧ a < 200) ∨ a = 256 := by
  simp only [scratch, temps, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

theorem mem_writes {a : ℕ} : a ∈ writes q n ↔
    (a = 227 ∨ (20 ≤ a ∧ a < 200) ∨ a = 256) ∨ (q ≤ a ∧ a < q+n*n) := by
  rw [writes, Finset.mem_union, mem_scratch, mem_rg]

theorem Layout.room (l : Layout W p q n) : 256 < W.hi :=
  l.srcHigh.trans_le ((Nat.le_add_right ..).trans l.srcEnd)

theorem Layout.rank (l : Layout W p q n) : n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.srcEnd

theorem Layout.square (l : Layout W p q n) : n*n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.dstEnd

theorem Layout.preserved (l : Layout W p q n) (fr : SameOutside (writes q n) s u) :
    (∀ a, 200 ≤ a → a < 256 → a ≠ 227 → u a = s a) ∧
    (∀ a ∈ rg p n, u a = s a) := by
  have := l.dstHigh
  refine ⟨fun a ha hb hc => fr _ (by rw [mem_writes]; omega), ?_⟩
  intro a ha
  have outside := Finset.disjoint_left.mp l.free ha
  have := l.srcHigh
  rw [mem_rg] at ha outside
  exact fr _ (by rw [mem_writes]; omega)

theorem Input.keep (h : Input p q z s) (l : Layout W p q n)
    (fr : SameOutside (writes q n) s u) : Input p q z u := by
  obtain ⟨bank, src⟩ := l.preserved fr
  exact ⟨(bank _ (by decide) (by decide) (by decide)).trans h.rank,
    (bank _ (by decide) (by decide) (by decide)).trans h.modulus,
    (bank _ (by decide) (by decide) (by decide)).trans h.source,
    (bank _ (by decide) (by decide) (by decide)).trans h.dest,
    fun i => (src _ (by rw [mem_rg]; omega)).trans (h.data i)⟩

theorem enough (hw : width P.size ≤ W.width) : 3*P.size+2 ≤ (W.env 0).width := by
  unfold width at hw
  simp only [Window.env]
  omega

theorem modBits (hw : width P.size ≤ W.width) :
    addressBits P ≤ (W.env 0).width := by
  change P.size ≤ _
  have := enough hw
  omega

/-- The selected register pair, with n and 1 standing for no pivot. -/
def choice (z : Residues n P) : ℕ × ℕ :=
  match Forced.firstIndex (fun i => (z i).val) with
  | none => (n, 1)
  | some i => (i.val, (z i).val)

theorem choice_bounds (z : Residues n P) [NeZero P] :
    (choice z).1 ≤ n ∧ (choice z).2 ≤ P := by
  unfold choice
  split
  · exact ⟨le_rfl, Nat.pos_of_ne_zero (NeZero.ne P)⟩
  · rename_i i _
    exact ⟨i.isLt.le, (ZMod.val_lt (z i)).le⟩

def gate (n g : ℕ) : ℕ := n * (1/g)

theorem gate_eq (n : ℕ) {g : ℕ} (hg : 0 < g) :
    gate n g = if g = 1 then n else 0 := by
  unfold gate
  split
  · rename_i h
    simp [h]
  · rw [Nat.div_eq_of_lt (show 1 < g by omega), Nat.mul_zero]

/-- The numeric tests actually made by the cell code, including the sentinel. -/
def matrix (z : Residues n P) (j : ℕ) (c : ℤ) : Forced.IntMatrix n :=
  fun i k => if i.val = j then
    if i = k then P else (-(↑(z k).val : ℤ) * c) % P
    else if i = k then 1 else 0

theorem matrix_sentinel (z : Residues n P) (c : ℤ) :
    matrix z n c = Forced.identityEntries n := by
  ext i k
  simp [matrix, Forced.identityEntries, i.isLt.ne]

theorem matrix_pivot (z : Residues n P) (j : Fin n) :
    matrix z j.val (Nat.gcdA (z j).val P) = Forced.pivotEntries z j := by
  ext i k
  simp only [matrix, Forced.pivotEntries, Forced.identityEntries, ← Fin.ext_iff]
  by_cases h : i = j
  · subst i
    simp [eq_comm]
  · simp [h]

def change (z : Residues n P) : Option (Forced.IntMatrix n) :=
  if n = 0 then none else Forced.computeChange z

theorem change_eq (z : Residues n P) [NeZero P] :
    change z = if 0 < gate n ((choice z).2.gcd P) then
      some (matrix z (choice z).1 (Nat.gcdA (choice z).2 P)) else none := by
  rw [gate_eq n (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne P)))]
  unfold change choice Forced.computeChange
  cases Forced.firstIndex (fun i => (z i).val) with
  | none => by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero, matrix_sentinel]
  | some j =>
    have hn := Nat.zero_lt_of_lt j.isLt
    by_cases hg : (z j).val.gcd P = 1 <;>
      simp [hn, hn.ne', Nat.Coprime, hg, matrix_pivot]

theorem prepare_projection {m : ℕ} (A : Spec.Basis m n) (z : Residues n P) :
    (Rect.prepare A z).map Prod.fst = change z := by
  unfold Rect.prepare change
  split
  · rfl
  · cases Forced.computeChange z <;> rfl

/-- On rejection the interpretation inspects only the flag. -/
def Output (q : ℕ) (D : Option (Forced.IntMatrix n)) (u : Memory) : Prop :=
  match D with
  | none => u 227 = 0
  | some B => u 227 = 1 ∧ Stored u q B

#print axioms choice
#print axioms matrix
#print axioms gate
#print axioms change
#print axioms change_eq
#print axioms prepare_projection

end CVPRelease.KernelRAM

