import ExactCVP.ReleaseShearRAMRows

/-!
# Local checks for the indirect instructions

InstructionBounds constrains the pointer of a load or store. To also
control the transferred data, check the next one or two instructions
after every load, and check that stores in each image are dominated
by the initialization of their source register. The two checks run
on the literal fragment at zero.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm (Instr init deterministicState bits_add_bound bits_sub_bound
  bits_mul_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (PriceTrace relocate Aligned)
open CenterRAM (image consumed)

/-- The next arithmetic instruction uses the loaded word. At most one
other load, into a distinct register, may intervene. -/
def observes (r : ℕ) : Program → Bool
  | .load d _ :: op :: _ => decide (r ≠ d) && consumed r op
  | op :: _ => consumed r op
  | [] => false

def loadOK : Instr → Program → Bool
  | .load r _, tail => observes r tail
  | _, _ => true

/-- A direct definition sufficient to initialize a store source. -/
def sets (r : ℕ) : Instr → Bool
  | .load d _ | .add d _ _ => decide (d = r)
  | _ => false

def zone (lo last pc : ℕ) : Bool := decide (lo ≤ pc ∧ pc < last)

def edge (r lo last pc : ℕ) (op : Instr) : Bool :=
  let entered (next : ℕ) := !zone lo last next || zone lo last pc || sets r op
  entered (pc+1) && match op with
    | .jmpPos _ t => entered t
    | _ => true

def sourceOK (a last pc : ℕ) : Instr → Bool
  | .store _ 20 => zone a last pc
  | .store _ 21 => zone (a+2) last pc
  | .store .. | .randBit .. | .halt => false
  | _ => true

def valid (a last pc : ℕ) (op : Instr) :=
  sourceOK a last pc op && edge 20 a last pc op && edge 21 (a+2) last pc op

def flow (a last : ℕ) : ℕ → Program → Bool
  | _, [] => true
  | pc, op :: tail => if valid a last pc op && loadOK op tail then flow a last pc.succ tail else false

private theorem observes_more {r : ℕ} {xs : Program} (h : observes r xs = true)
    (ys : Program) : observes r (xs ++ ys) = true := by
  match xs with
  | [] => cases h
  | [i] => cases i <;> first | exact h | cases h
  | i :: _ :: _ => cases i <;> exact h

theorem flow_join {a last pc : ℕ} {xs ys : Program}
    (h : flow a last pc xs = true) (g : flow a last (pc+xs.length) ys = true) :
    flow a last pc (xs ++ ys) = true := by
  induction xs generalizing pc with
  | nil => exact g
  | cons op xs ih =>
    rw [flow] at h
    split at h
    case isFalse => cases h
    rename_i ok
    have more : loadOK op (xs ++ ys) = true := by
      have hit := (Bool.and_eq_true_iff.mp ok).2
      cases op <;> first | exact hit | exact observes_more hit ys
    rw [List.cons_append, flow, more, (Bool.and_eq_true_iff.mp ok).1]
    rw [List.length_cons, show pc+(xs.length+1) = pc.succ+xs.length by omega] at g
    exact ih h g

/-- Register 20 is live after instruction 19 in the single image, or 27
in the batch. Register 21 is initialized two instructions later. Check
the header and columns separately and join at their actual offsets. -/
theorem part_header : flow 20 120 5 (fragment ctl (lowered header) 5) = true := rfl
theorem part_columns : flow 20 120 56 (fragment ctl (lowered columns) 56) = true := rfl

theorem text_flow : flow 20 120 0 (image text) = true := by
  let start := fragment ctl (lowered (block setupOps)) 0
  let head := fragment ctl (lowered header) 5
  let cols := fragment ctl (lowered columns) 56
  have split : image text = start ++ (head ++ cols) := rfl
  rw [split]
  exact flow_join (by rfl) (flow_join part_header part_columns)

theorem batch_flow : flow 28 131 0 (image batchText) = true := by
  let begin := fragment ctl (lowered (block batchInit)) 0 ++
    [.jmpPos 80 7, .const 256 1, .jmpPos 256 131] ++ fragment ctl (lowered (block selectOps)) 7
  let head := fragment ctl (lowered header) 13
  let cols := fragment ctl (lowered columns) 64
  let last : Program := [.add 81 61 83, .const 256 1, .jmpPos 256 4]
  have split : image batchText = begin ++ (head ++ (cols ++ last)) := by
    change fragment ctl (.seq (lowered (block batchInit)) (.whilePos 80
      (.seq (lowered (block selectOps)) (.seq (.seq (lowered header) (lowered columns))
        (lowered (block bumpOps)))))) 0 = _
    rw [LinftySVP.Algorithm.Structured.fragment_seq,
      LinftySVP.Algorithm.Structured.fragment_whilePos,
      LinftySVP.Algorithm.Structured.fragment_seq,
      LinftySVP.Algorithm.Structured.fragment_seq,
      LinftySVP.Algorithm.Structured.fragment_seq]
    simp only [List.append_assoc]
    rfl
  rw [split]
  have h : flow 28 131 13 head = true := rfl
  have c : flow 28 131 64 cols = true := rfl
  exact flow_join (by rfl) (flow_join h (flow_join c (by rfl)))

variable {a last pc base r : ℕ} {op : Instr} {P : Program}

theorem flow_fetch (h : flow a last base P = true) (fetch : P[pc]? = some op) :
    valid a last (base+pc) op = true ∧ loadOK op (P.drop (pc+1)) = true := by
  induction P generalizing base pc with
  | nil => simp at fetch
  | cons i tail ih =>
    rw [flow] at h
    split at h
    case isFalse => cases h
    rename_i ok
    rw [Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl := Option.some.inj fetch
      exact ok
    | succ pc =>
      rw [show base+pc.succ = base+1+pc by omega]
      exact ih h (pc := pc) fetch

theorem observed {tail : Program} (h : observes r tail = true) :
    ∃ i, tail[0]? = some i ∧ (consumed r i = true ∨
      ∃ d b j, i = .load d b ∧ r ≠ d ∧ tail[1]? = some j ∧ consumed r j = true) := by
  cases tail with
  | nil => cases h
  | cons i tail =>
    refine ⟨i, rfl, ?_⟩
    cases i <;> try exact Or.inl h
    case load d b =>
      cases tail with
      | nil => cases h
      | cons j _ =>
        rw [observes, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .inr ⟨d,b,j,rfl,h.1,rfl,h.2⟩

theorem consumed_word {cells d : ℕ} {m : Memory} (h : consumed r op = true)
    (b : InstructionBounds cells d m op) : bits (m r) ≤ d := by
  cases op <;> simp [consumed, CenterRAM.uses, InstructionBounds] at h b
  all_goals rcases h with rfl | rfl <;> first | exact b.2.2.2.1 | exact b.2.2.2.2

theorem edge_step {s : State} (ok : edge r a last s.pc op = true)
    (on : zone a last (deterministicState s op).pc = true) :
    zone a last s.pc = true ∨ sets r op = true := by
  have h := Bool.and_eq_true_iff.mp ok
  have next := h.1
  by_cases same : (deterministicState s op).pc = s.pc + 1
  · rw [same] at on
    simpa only [on, Bool.not_true, Bool.false_or, Bool.or_eq_true] using next
  cases op <;> try exact (same rfl).elim
  case halt => exact Or.inl on
  case jmpPos reg target =>
    have hit : (deterministicState s (.jmpPos reg target)).pc = target := by
      change (if 0 < s.mem reg then target else s.pc+1) = _
      split
      · rfl
      · exact (same (by change (if 0 < s.mem reg then target else s.pc+1) = _; split <;> omega)).elim
    rw [hit] at on
    simpa only [on, Bool.not_true, Bool.false_or, Bool.or_eq_true] using h.2

end CVPRelease.ShearRAM
