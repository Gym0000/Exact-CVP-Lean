import ExactCVP.ReleaseTinyScanAccess

/-! # Initialization of branch operands in the fixed image -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


open LinftySVP.Algorithm (Instr deterministicState)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

/-- Branch registers known to have received a write at each relative PC.
The control register is needed only on the second tick of a transfer. -/
def needed (i : ℕ) : List ℕ :=
  (if 1 ≤ i then [30] else []) ++
  (if 4 ≤ i then [217] else []) ++
  (if 13 ≤ i ∧ i ≤ 98 then [21] else []) ++
  (if 39 ≤ i ∧ i ≤ 98 then [26] else []) ++
  (if i ∈ [8,20,34,44,49,53,62,71,80,93,98] then [256] else [])

def directDest : Instr → Option ℕ
  | .const r _ | .add r _ _ | .sub r _ _ | .mul r _ _ | .ediv r _ _ | .emod r _ _
  | .load r _ => some r
  | _ => none

/-- Both successors of a conditional must have their required words.
An indirect store is never relied upon to initialize a register. -/
def valid (i : ℕ) (op : Instr) : Bool :=
  let carry := (needed (i+1)).all fun r => decide (r ∈ needed i ∨ directDest op = some r)
  match op with
  | .halt | .randBit _ => false
  | .jmpPos r t => carry && decide (r ∈ needed i) && (needed t).all (fun x => decide (x ∈ needed i))
  | _ => carry

def checked : ℕ → Program → Bool
  | _, [] => true
  | i, op :: rest => valid i op && checked (i+1) rest

theorem image_checked : checked 0 (program 0) = true := rfl

variable {i j k r base : ℕ} {op : Instr} {P : Program} {s v : State}

theorem checked_fetch (ok : checked i P = true) (fetch : P[j]? = some op) :
    valid (i+j) op = true := by
  induction P generalizing i j with
  | nil => simp at fetch
  | cons head tail ih =>
    rw [checked, Bool.and_eq_true] at ok
    cases j with
    | zero =>
      obtain rfl : head = op := Option.some.inj fetch
      exact ok.1
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact ih ok.2 (j := j) fetch

theorem valid_image (fetch : (program 0)[j]? = some op) : valid j op = true := by
  simpa only [Nat.zero_add] using checked_fetch image_checked fetch

theorem test_ready (h : valid i (.jmpPos r j) = true) : r ∈ needed i := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem forward (ok : valid i op = true) (h : r ∈ needed (i+1)) :
    r ∈ needed i ∨ directDest op = some r := by
  have carry : (needed (i+1)).all (fun x => decide (x ∈ needed i ∨ directDest op = some x))
      = true := by
    cases op <;> simp only [valid, Bool.and_eq_true] at ok <;>
      first | exact ok | exact ok.1.1 | cases ok
  exact of_decide_eq_true (List.all_eq_true.mp carry r h)

theorem next_ready (ok : valid s.pc op = true)
    (h : r ∈ needed (deterministicState s op).pc) :
    r ∈ needed s.pc ∨ writeTarget s.mem op = some r := by
  have fall (hc : r ∈ needed (s.pc+1)) : r ∈ needed s.pc ∨ writeTarget s.mem op = some r := by
    rcases forward ok hc with before | dest
    · exact .inl before
    · right
      cases op <;> first | exact dest | cases dest
  cases op with
  | jmpPos a t =>
    change r ∈ needed (if 0 < s.mem a then t else s.pc+1) at h
    split at h
    · simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
      exact .inl (ok.2 r h)
    · exact fall h
  | halt | randBit => cases ok
  | _ => exact fall h

/-- Moving the code changes just the absolute targets. -/
def relocate (base : ℕ) : Instr → Instr
  | .jmpPos a t => .jmpPos a (base+t)
  | op => op

theorem shift (base : ℕ) (t : LinftySVP.Algorithm.Structured.Stmt) (p : ℕ) :
    fragment ctl t (base+p) = (fragment ctl t p).map (relocate base) := by
  induction t generalizing p with
  | skip => rfl
  | atom o => cases o <;> rfl
  | seq a b ha hb =>
    rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq,
      List.map_append, Nat.add_assoc, ha, hb]
  | ifPos r a b ha hb =>
    simp only [LinftySVP.Algorithm.Structured.fragment_ifPos, List.map_append, List.map_cons,
      List.map_nil, Nat.add_assoc, ha, hb, relocate]
  | whilePos r b hb =>
    simp only [LinftySVP.Algorithm.Structured.fragment_whilePos, List.map_append, List.map_cons,
      List.map_nil, Nat.add_assoc, hb, relocate]

theorem relocated (code : At P base (program base)) (fetch : (program 0)[i]? = some op) :
    P[base+i]? = some (relocate base op) ∧ i < 102 := by
  have lt : i < (program 0).length := (List.getElem?_eq_some_iff.mp fetch).choose
  rw [show program base = (program 0).map (relocate base) from shift base (lowered text) 0] at code
  rw [code i (by simpa using lt), List.getElem?_map, fetch]
  exact ⟨rfl, lt.trans_eq (length _)⟩

#print axioms image_checked
#print axioms next_ready
#print axioms relocated

end CVPRelease.TinyScan
