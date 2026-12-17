import ExactCVP.ReleasePackRowsAccess

/-!
# Address and multiplicity guarantees

The exact observation list lets us count accesses even when the destination
already holds the right value. These counts use only opcode observations.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access indirect)
open Edge (Log loopLog loopLog_all)
open Split (IntTable)

variable {W : Window} {m : Memory} {u d w src dst : ℕ} {X : IntTable u d}

def reads (a : ℕ) : Option Access → Bool
  | some (.read p _) => p == a
  | _ => false

def stores (a : ℕ) : Option Access → Bool
  | some (.write p _) => p == a
  | _ => false

private theorem loop_count {n : ℕ} {f : Fin n → Log} {test : Option Access → Bool}
    (skip : test none = false) (k : ℕ)
    (body : ∀ i, (f i).countP test = if i.val = k then 1 else 0) (j : ℕ) (hj : j ≤ n) :
    (loopLog f j hj).countP test = if k < j then 1 else 0 := by
  induction j with
  | zero => simp [loopLog, skip]
  | succ j ih =>
    rw [loopLog, List.countP_append, List.countP_append, List.countP_append, body, ih]
    simp only [List.countP_cons, List.countP_nil, skip, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, Nat.zero_add]
    split_ifs <;> omega

private theorem setup_count {test : Option Access → Bool} (skip : test none = false) (w : ℕ) :
    (setupLog w).countP test = 0 := by
  have none : (loopLog (fun _ : Fin w => [none, none, none]) w le_rfl).countP test = 0 := by
    apply List.countP_eq_zero.mpr
    exact loopLog_all (by simp [skip]) (by simp [skip]) _ _
  rw [setupLog, powerLog, List.countP_append, List.countP_append, List.countP_append, none]
  simp [skip]

/-- Exactly one indirect store targets any given key cell. -/
theorem one_store (src dst w : ℕ) (X : IntTable u d) (i : Fin u) :
    (packLog src dst w X).countP (stores (dst+i.val)) = 1 := by
  rw [packLog, List.countP_append, setup_count (test := stores _) rfl, Nat.zero_add]
  have body (k : Fin u) : (bodyLog src dst w X k).countP (stores (dst+i.val)) =
      if k.val = i.val then 1 else 0 := by
    have noStore : (rowLog (src + k.val*d) (X k)).countP (stores (dst+i.val)) = 0 := by
      apply List.countP_eq_zero.mpr
      exact loopLog_all (by simp [stores]) (by simp [digitLog, stores]) _ _
    rw [bodyLog, List.countP_append, List.countP_append, noStore]
    simp [stores]
  rw [loop_count rfl i.val body, ite_eq_left i.isLt]

private theorem same_cell (i k : Fin u) (j r : Fin d)
    (eq : src+k.val*d+j.val = src+i.val*d+r.val) : k = i ∧ j = r := by
  rcases lt_trichotomy k.val i.val with h | h | h
  · have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    omega
  · have e : k = i := Fin.ext h
    subst k
    exact ⟨rfl, Fin.ext (by omega)⟩
  · have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    omega

/-- Every input coordinate is loaded once, including the last one. -/
theorem one_read (src dst w : ℕ) (X : IntTable u d) (i : Fin u) (r : Fin d) :
    (packLog src dst w X).countP (reads (src+i.val*d+r.val)) = 1 := by
  rw [packLog, List.countP_append, setup_count (test := reads _) rfl, Nat.zero_add]
  have body (k : Fin u) : (bodyLog src dst w X k).countP (reads (src+i.val*d+r.val)) =
      if k.val = i.val then 1 else 0 := by
    rw [bodyLog, List.countP_append, List.countP_append, List.countP_replicate]
    change 0 + (_ + 0) = _
    rw [Nat.zero_add, Nat.add_zero]
    by_cases e : k.val = i.val
    · have eq : k = i := Fin.ext e
      subst k
      have digit (j : Fin d) : (digitLog (src+i.val*d) (X i) j).countP
          (reads (src+i.val*d+r.val)) = if j.val = d-(r.val+1) then 1 else 0 := by
        simp [digitLog, List.countP_cons, reads, forward]
        split_ifs <;> omega
      rw [rowLog, loop_count rfl (d-(r.val+1)) digit]
      simp [show d-(r.val+1) < d by omega]
    · rw [ite_eq_right e]
      apply List.countP_eq_zero.mpr
      refine loopLog_all (by simp [reads]) ?_ _ _
      intro j
      have ne : src+k.val*d+(forward j).val ≠ src+i.val*d+r.val :=
        fun eq => e (congrArg Fin.val (same_cell i k (forward j) r eq).1)
      simp [digitLog, reads, ne]
  rw [loop_count rfl i.val body, ite_eq_left i.isLt]

/-- The address, source value or stored key, and width for a fetched
indirect instruction. Direct instructions have observation none. -/
def Allowed (W : Window) (m : Memory) (src dst w : ℕ) (X : IntTable u d) :
    Option Access → Prop
  | none => True
  | some (.read a z) =>
      256 < a ∧ a < W.hi ∧ a ∈ rg src (u*d) ∧ a ∉ rg dst u ∧ m a = z ∧ bits z ≤ w
  | some (.write a z) =>
      256 < a ∧ a < W.hi ∧ a ∈ rg dst u ∧ bits z ≤ keyBits w d ∧
        ∃ i : Fin u, a = dst+i.val ∧ z = (keys w X i : ℤ)

theorem packLog_allowed (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) :
    ∀ a ∈ packLog src dst w X, Allowed W m src dst w X a := by
  have skip : Allowed W m src dst w X none := trivial
  have pow : ∀ a ∈ loopLog (fun _ : Fin w => [none, none, none]) w le_rfl,
      Allowed W m src dst w X a := loopLog_all skip (by simp [skip]) _ _
  rw [packLog, List.forall_mem_append]
  refine ⟨?_, loopLog_all skip ?_ _ _⟩
  · rw [setupLog, powerLog, List.forall_mem_append, List.forall_mem_append,
      List.forall_mem_append]
    exact ⟨by simp [skip], ⟨by simp [skip], pow⟩, by simp [skip]⟩
  intro i
  rw [bodyLog, List.forall_mem_append, List.forall_mem_append]
  have put : Allowed W m src dst w X (some (.write (dst+i.val) (keys w X i : ℤ))) := by
    have low := lay.destHigh
    have high := lay.destEnd
    exact ⟨by omega, by omega, mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩,
      Nat.size_le.mpr (keys_lt hx i), i, rfl, rfl⟩
  refine ⟨by simp [skip], loopLog_all skip ?_ _ _, by simp [skip, put]⟩
  intro j
  have mem := Edge.row_mem src i (forward j)
  have low := lay.sourceHigh
  have high := lay.sourceEnd
  have bound := mem_rg.mp mem
  have read : Allowed W m src dst w X
      (some (.read (src+i.val*d+(forward j).val) (X i (forward j)))) :=
    ⟨by omega, by omega, mem, Finset.disjoint_left.mp lay.separate mem,
      input.table i (forward j), hx i (forward j)⟩
  simp [digitLog, read, skip]

/-- No indirect access touches the unused high bank or reads the dirty
output area, at any placement or any reachable tick of the packer. -/
theorem pack_indirect_safe (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    ∀ k < packTicks u d w, ∀ v ∈ (run P k s).support,
      Allowed W m src dst w X (indirect v.mem P[v.pc]?) := by
  intro k hk v hv
  have len : k < (packLog src dst w X).length := by rw [packLog_length]; exact hk
  rw [pack_accesses lay input hx wide P s hm live code k len v hv]
  exact packLog_allowed lay input hx _ (List.getElem_mem len)

#print axioms one_store
#print axioms one_read
#print axioms pack_indirect_safe

end CVPRelease.PackRows
