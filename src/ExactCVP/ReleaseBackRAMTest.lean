import ExactCVP.ReleaseBackRAMBoundary
import ExactCVP.ReleaseBackRAMAccess

/-!
# Physical boundary examples

These initial memories leave the output and all working cells arbitrary.
The tests place the last output word at the exclusive bound minus one.
-/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (Fits RowAt TableAt)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

namespace Test

def matrix : Table 2 := ![![2, -3], ![7, 2]]
def target : Vec 2 := ![-3, -3]
def shift : Vec 2 := ![-4, 3]

theorem small : Small 3 matrix target shift := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

/-- Row 1 rounds -3/2 to -1, then adds 3. Row 0 sees dot product -6,
rounds 3/2 to 2, then adds -4. -/
theorem shifted_values : Backsolve.solve matrix target shift 2 = ![-2, 2] := by
  funext i
  fin_cases i <;> decide

theorem column_values :
    Backsolve.solve matrix (column matrix 1) (fun _ => 0) 1 = ![-1, 0] := by
  funext i
  fin_cases i <;> decide

noncomputable def data (s : Mem) : Mem :=
  (((s.update 258 2).update 259 (-3)).update 260 7).update 261 2

noncomputable def header (s : Mem) (p : Ports) (n k : ℕ) : Mem :=
  let a := (((s.update 210 n).update 211 k).update 212 p.matrix).update 213 p.target
  let b := (a.update 214 p.out).update 215 p.stride
  if p.shifted then (b.update 216 p.off).update 217 1 else b.update 217 0

theorem header_args (s : Mem) (p : Ports) (n k : ℕ) : Args p n k (header s p n k) := by
  cases mode : p.shifted <;> constructor <;> simp [header, mode, Finsupp.update_apply]

theorem header_keep (s : Mem) (p : Ports) (n k a : ℕ) (high : 217 < a) :
    header s p n k a = s a := by
  have ne (j : ℕ) (hj : j ≤ 217) : a ≠ j := by omega
  cases mode : p.shifted <;> simp [header, mode, Finsupp.update_apply,
    ne 210 (by decide), ne 211 (by decide), ne 212 (by decide), ne 213 (by decide),
    ne 214 (by decide), ne 215 (by decide), ne 216 (by decide), ne 217 (by decide)]

def cp := columnPorts 258 262 (1 : Fin 2)
def vp := vectorPorts 258 262 266 264

noncomputable def columnEntry (s : Mem) := header (data s) cp 2 1

noncomputable def vectorEntry (s : Mem) :=
  let t := ((((data s).update 262 (-3)).update 263 (-3)).update 264 (-4)).update 265 3
  header t vp 2 2

theorem column_layout : Layout (window 264 2 3 2) cp 2 := by
  have bufs : Buffers (window 264 2 3 2) 258 262 2 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl (by decide))⟩
  exact bufs.columnLayout 1

theorem vector_layout : Layout (window 268 2 3 1) vp 2 := by
  have bufs : Buffers (window 268 2 3 1) 258 266 2 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl (by decide))⟩
  exact bufs.vectorLayout (q := 262) (off := 264) (by decide) (by decide)
    (apart_disjoint (.inl (by decide))) (by decide) (by decide) (apart_disjoint (.inl (by decide)))

theorem column_data (s : Mem) :
    Input cp 1 matrix (column matrix 1) (fun _ => 0) (columnEntry s) := by
  apply column_input (header_args (data s) cp 2 1)
  intro i j
  rw [header_keep _ _ _ _ _ (by omega)]
  fin_cases i <;> fin_cases j <;> norm_num [data, matrix, Finsupp.update_apply]

theorem vector_data (s : Mem) : Input vp 2 matrix target shift (vectorEntry s) := by
  unfold vectorEntry
  apply vector_input (header_args _ vp 2 2)
  · intro i j
    rw [header_keep _ _ _ _ _ (by omega)]
    fin_cases i <;> fin_cases j <;> norm_num [data, matrix, Finsupp.update_apply]
  · intro i
    rw [header_keep _ _ _ _ _ (by omega)]
    fin_cases i <;> norm_num [target, Finsupp.update_apply]
  · intro i
    rw [header_keep _ _ _ _ _ (by omega)]
    fin_cases i <;> norm_num [shift, Finsupp.update_apply]

/-- The unused pointer register and adjacent words survive the column call. -/
theorem signed_column (s : Mem) :
    Runs (window 264 2 3 2) backText (columnEntry s) 74 (writes 262 2) (fun y =>
      y 262 = -1 ∧ y 263 = 0 ∧ y 216 = s 216 ∧ y 257 = s 257 ∧ y 264 = s 264) := by
  obtain ⟨_, path, result⟩ := back_exact column_layout (by decide) (column_data s)
    (column_small 1 small.matrix) (window_fits ..)
  have vals := result.values
  rw [column_values] at vals
  apply path.runs
  refine ⟨vals 0, vals 1, ?_, ?_, ?_⟩
  · rw [path.frame 216 (by decide)]
    simp [columnEntry, header, data, cp, columnPorts, Finsupp.update_apply]
  · rw [path.frame 257 (by decide)]
    simp [columnEntry, header, data, cp, columnPorts, Finsupp.update_apply]
  · rw [path.frame 264 (by decide)]
    simp [columnEntry, header, data, cp, columnPorts, Finsupp.update_apply]

theorem signed_vector (s : Mem) :
    Runs (window 268 2 3 1) backText (vectorEntry s) 124 (writes 266 2) (fun y =>
      y 266 = -2 ∧ y 267 = 2 ∧ y 264 = -4 ∧ y 265 = 3 ∧ y 26 = 0) := by
  obtain ⟨_, path, result⟩ := back_exact vector_layout le_rfl (vector_data s) small (window_fits ..)
  have vals := result.values
  rw [shifted_values] at vals
  exact path.runs ⟨vals 0, vals 1, result.input.shift 0, result.input.shift 1, result.live.count⟩

/-- Place the vector example after 211 arbitrary instructions, with
an arbitrary continuation. Both the return PC and the exclusive memory
limit are 268. The price bound is 6589 per tick at 80 operand bits. -/
theorem placed_vector (left right : Code) (len : left.length = 211) (x : MachineState)
    (pc : x.pc = 211) (live : x.halted = false) (s : Mem) (mem : x.mem = vectorEntry s) :
    ∃ z, execute (left ++ backProgram 211 ++ right) 124 x = PMF.pure z ∧
      z.pc = 268 ∧ z.halted = false ∧ z.time ≤ x.time + 817036 ∧
      z.mem 266 = -2 ∧ z.mem 267 = 2 := by
  have code : At (left ++ backProgram 211 ++ right) x.pc (backProgram x.pc) := by
    rw [pc, List.append_assoc]
    have placed := (LinftySVP.Algorithm.Structured.At.self
      (left ++ (backProgram 211 ++ right))).right.left
    rw [Nat.zero_add, len] at placed
    exact placed
  have h : Input vp 2 matrix target shift x.mem := mem.symm ▸ vector_data s
  obtain ⟨z, paid, result, _⟩ := back_paid (L := 268) vector_layout le_rfl h small live code
    (by omega)
  have vals := result.values
  rw [shifted_values] at vals
  have cost := paid.time
  rw [show charge 268 268 2 2 3 vp.stride = 817036 by decide] at cost
  exact ⟨z, paid.run_eq, paid.next.trans (by rw [pc]), paid.live, cost, vals 0, vals 1⟩

def nonpos : Table 2 := ![![0,5], ![6,-2]]
def shared : Vec 2 := ![-3,-4]
def np := vectorPorts 258 262 264 262

noncomputable def nonposEntry (s : Mem) : Mem :=
  let a := (((s.update 258 0).update 259 5).update 260 6).update 261 (-2)
  header ((a.update 262 (-3)).update 263 (-4)) np 2 2

/-- The target doubles as the offset table. The first division executed
is -10 divided by -4, with Euclidean quotient 3. The second is by zero. -/
theorem nonpositive_diagonal (s : Mem) :
    Runs (window 266 2 3 1) backText (nonposEntry s) 124 (writes 264 2)
      (fun y => y 264 = -3 ∧ y 265 = -1) := by
  have bufs : Buffers (window 266 2 3 1) 258 264 2 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl (by decide))⟩
  have lay : Layout (window 266 2 3 1) np 2 := bufs.vectorLayout
    (q := 262) (off := 262) (by decide) (by decide) (apart_disjoint (.inl (by decide)))
    (by decide) (by decide) (apart_disjoint (.inl (by decide)))
  have fit : Fits 3 shared := by intro i; fin_cases i <;> decide
  have bounded : Small 3 nonpos shared shared := by
    refine ⟨?_, fit, fit⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have table : TableAt (nonposEntry s) 258 nonpos := by
    intro i j
    unfold nonposEntry
    rw [header_keep _ _ _ _ _ (by omega)]
    fin_cases i <;> fin_cases j <;> norm_num [nonpos, Finsupp.update_apply]
  have source : RowAt (nonposEntry s) 262 shared := by
    intro i
    unfold nonposEntry
    rw [header_keep _ _ _ _ _ (by omega)]
    fin_cases i <;> norm_num [shared, Finsupp.update_apply]
  have input : Input np 2 nonpos shared shared (nonposEntry s) :=
    vector_input (header_args _ np 2 2) table source source
  obtain ⟨_, path, result⟩ := back_exact lay le_rfl input bounded (window_fits ..)
  exact path.runs ⟨(result.values 0).trans (by decide), (result.values 1).trans (by decide)⟩

/-- No matrix or target words are installed for this zero-cut call. -/
theorem just_clear (s : Mem) :
    Runs (window 264 2 0 2) backText (header s cp 2 0) 24 (writes 262 2)
      (fun y => y 262 = 0 ∧ y 263 = 0 ∧ y 258 = s 258) := by
  have bufs : Buffers (window 264 2 0 2) 258 262 2 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl (by decide))⟩
  obtain ⟨_, path, _, _, _, cells⟩ :=
    zero_cut_exact (bufs.columnLayout 1) (header_args s cp 2 0)
  exact path.runs ⟨cells 0, cells 1, (path.frame 258 (by decide)).trans
    (header_keep _ _ _ _ _ (by decide))⟩

def emptyPorts : Ports := ⟨258,258,258,0,0,false⟩

theorem empty_run (s : Mem) :
    Runs (window 258 0 0 0) backText (header s emptyPorts 0 0) 12 (writes 258 0)
      (fun y => y 26 = 0 ∧ y 258 = s 258) := by
  have lay : Layout (window 258 0 0 0) emptyPorts 0 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl (by decide)),
      by decide, fun i => Fin.elim0 i, by simp [emptyPorts]⟩
  obtain ⟨_, path, _, live, _, _⟩ := zero_cut_exact lay (header_args s emptyPorts 0 0)
  exact path.runs ⟨live.count, (path.frame 258 (by decide)).trans
    (header_keep _ _ _ _ _ (by decide))⟩

#print axioms signed_column
#print axioms signed_vector
#print axioms placed_vector
#print axioms nonpositive_diagonal
#print axioms just_clear
#print axioms empty_run

end Test
end CVPRelease.BackRAM
