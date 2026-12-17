import ExactCVP.ReleaseMatVecPlaced

/-! # Boundary executions and a concrete separation of the two contracts -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

variable {W : Window} {s : Memory} {p q r m n w : ℕ} {a : ℤ} {ok : Bool}

/-- No columns is an accepted empty dot product even at zero word width. -/
theorem zero_columns (lay : Layout W p q r m 0) (args : Args p q r m 0 a true s)
    (ha : bits a ≤ w) (hw : 3*w ≤ W.width) :
    Runs W rawText s (8+15*m) (writes r m) (fun u => RowAt u r (0 : Vec m)) := by
  have empty : Inputs p q w (0 : Mat m 0) 0 s :=
    ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  obtain ⟨u, path, out, _⟩ := raw_exact lay args empty ha hw
  rw [(rate m 0).1, Nat.mul_zero, Nat.zero_add, Nat.mul_comm m] at path
  exact path.runs (fun i => by simpa [product] using out i)

/-- No rows needs no hypothesis at all on the contents of either source. -/
theorem zero_rows (lay : Layout W p q r 0 n) (args : Args p q r 0 n a ok s)
    (ha : bits a ≤ (W.env 0).width) :
    Runs W rawText s 8 scratch (fun u => RowAt u r (0 : Vec 0)) := by
  obtain ⟨u, init, live, _⟩ := start_exact lay args true ha
  have off : ¬0 < u 26 := by rw [live.count]; simp
  have wide : bits (u 26) ≤ (W.env 0).width := by rw [live.count]; exact Nat.zero_le _
  have loop := stopped (r := 26) (t := rowBody) lay.room (show ctl ∈ scratch by decide) off wide
  exact (init.seq loop).runs (fun i => Fin.elim0 i)

namespace Boundary

def window : Window := ⟨258, 308, 9, by decide⟩

theorem layout : Layout window 300 304 306 2 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide))⟩

def change : Mat 2 2 := !![2, -4; 1, 5]
def reply : Vec 2 := ![-1, 1]
def call : Call 2 2 := ⟨0, change, -3⟩

/-- The caller can provide dirty registers, control and destination words.
The output interval ends exactly at the exclusive upper bound. -/
noncomputable def exampleMem (ok : Bool) (old : ℤ) : Memory :=
  let s : Memory := 0
  let t := ((((s.update 20 old).update 21 old).update 22 old).update 256 old)
  let t := ((t.update 306 old).update 307 old)
  let t := (((t.update 210 2).update 211 2).update 212 300)
  let t := (((t.update 213 304).update 214 306).update 215 (-3))
  let t := t.update 216 (if ok then 1 else 0)
  let t := (((t.update 300 2).update 301 (-4)).update 302 1).update 303 5
  (t.update 304 (if ok then -1 else old)).update 305 (if ok then 1 else -old)

theorem args (ok : Bool) (old : ℤ) : Args 300 304 306 2 2 (-3) ok (exampleMem ok old) := by
  constructor <;> simp [exampleMem, Finsupp.update_apply]

theorem inputs (old : ℤ) : Inputs 300 304 3 change reply (exampleMem true old) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [exampleMem, Finsupp.update_apply, change]
  · intro j
    fin_cases j <;> simp [exampleMem, Finsupp.update_apply, reply]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

theorem raw_value : product (-3) change reply = ![18, -12] := by
  funext i
  fin_cases i <;> simp [product, Matrix.mulVec, dotProduct, Fin.sum_univ_two, change, reply]

theorem decoded_value : call.decode reply = ![-9, 6] := by
  funext i
  fin_cases i <;> decide

/-- D*x is (-6,4), with gcd two and negative leading sign. -/
theorem different : product call.multiplier call.change reply ≠ call.decode reply := by
  change product (-3) change reply ≠ _
  rw [raw_value, decoded_value]
  intro eq
  have contra := congrFun eq 0
  norm_num at contra

/-- Even the identity change can need sign normalization. Both one-dimensional
unit vectors have the same length for the identity query. -/
theorem identity_sign :
    let c : Call 1 1 := ⟨1, Forced.identityEntries 1, 1⟩
    let x : Vec 1 := ![-1]
    product c.multiplier c.change x 0 = -1 ∧ c.decode x 0 = 1 := by
  intro c x
  constructor
  · simp [c, x, product, Forced.identityEntries_eq]
  · decide

theorem negative_raw (old : ℤ) :
    Runs window rawText (exampleMem true old) 78 (writes 306 2)
      (fun u => RowAt u 306 ![18, -12]) := by
  obtain ⟨_, path, out, _⟩ := raw_exact layout (args true old) (inputs old) (by decide) (by decide)
  rw [raw_value] at out
  exact path.runs out

/-- Reinterpret the first row alone as a 1 by 2 matrix. The unused second
output word must retain its entry value. -/
theorem rectangular (old : ℤ) :
    let s := (exampleMem true old).update 210 1
    Runs window rawText s 43 (writes 306 1) (fun u => u 306 = 18 ∧ u 307 = old) := by
  intro s
  have shape : Layout window 300 304 306 1 2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide))⟩
  have abi : Args 300 304 306 1 2 (-3) true s := by
    constructor <;> simp [s, exampleMem, Finsupp.update_apply]
  let D : Mat 1 2 := fun _ => change 0
  have data : Inputs 300 304 3 D reply s := by
    refine ⟨?_, ?_, fun _ => (inputs old).matrixBits 0, (inputs old).vectorBits⟩
    · intro i j
      fin_cases i
      simpa [s, Finsupp.update_apply, D, show 300 + j.val ≠ 210 by omega] using (inputs old).data 0 j
    · intro j
      simpa [s, Finsupp.update_apply, show 304 + j.val ≠ 210 by omega] using (inputs old).vec j
  obtain ⟨u, path, row, _⟩ := raw_exact shape abi data (by decide) (by decide)
  refine path.runs ⟨(row 0).trans (congrFun raw_value 0), ?_⟩
  rw [path.frame 307 (by decide)]
  simp [s, exampleMem, Finsupp.update_apply]

theorem negative_decoder (old : ℤ) :
    Runs window decodeText (exampleMem true old) (decodeTicks 2 3) (writes 306 2)
      (fun u => RowAt u 306 ![-9, 6]) := by
  rw [← decoded_value]
  exact decode_run (c := call) layout (args true old) (inputs old) (by decide) (by decide)

/-- In particular the stale reply may be wider than the entire operand envelope. -/
theorem dirty (old : ℤ) :
    (exampleMem false old) 304 = old ∧ (exampleMem false old) 305 = -old ∧
    Runs window rawText (exampleMem false old) 38 (writes 306 2)
      (fun u => u 306 = 0 ∧ u 307 = 0 ∧ u 304 = old ∧ u 305 = -old) ∧
    Runs window decodeText (exampleMem false old) 42 (writes 306 2)
      (fun u => u 306 = 0 ∧ u 307 = 0 ∧ u 304 = old ∧ u 305 = -old) := by
  have left : exampleMem false old 304 = old := by simp [exampleMem, Finsupp.update_apply]
  have right : exampleMem false old 305 = -old := by simp [exampleMem, Finsupp.update_apply]
  have result {u : Memory} (fr : SameOutside (writes 306 2) (exampleMem false old) u)
      (row : RowAt u 306 (0 : Vec 2)) :
      u 306 = 0 ∧ u 307 = 0 ∧ u 304 = old ∧ u 305 = -old :=
    ⟨row 0, row 1, (fr _ (by decide)).trans left, (fr _ (by decide)).trans right⟩
  obtain ⟨_, path, row, _⟩ := reject_exact layout (args false old)
    (b := true) (w := 3) (by decide) (by decide)
  obtain ⟨_, other, row', _⟩ := decode_reject_exact layout (args false old)
  exact ⟨left, right, path.runs (result path.frame row), other.runs (result other.frame row')⟩

end Boundary

#print axioms zero_rows
#print axioms zero_columns
#print axioms Boundary.negative_raw
#print axioms Boundary.negative_decoder
#print axioms Boundary.rectangular
#print axioms Boundary.identity_sign
#print axioms Boundary.dirty
#print axioms Boundary.different

end CVPRelease.MatVec
