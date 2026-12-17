import ExactCVP.ReleaseReverseRAMRuns

/-!
# Indirect data in the actual instruction list

InstructionBounds by itself only limits the pointer operand of a load
or store. Each load here is consumed immediately. Register 21 is seeded
at PC 0, and 244 at PC 186. No earlier jump can bypass the latter seed
and still reach the store inside the fragment.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated relocate_load consumed)

def seeds (pc : ℕ) (i : Instr) : Bool :=
  if pc = 0 then decide (i = .const 21 0)
  else if pc = 186 then decide (i = .add 244 230 242)
  else true

/-- Enumerate the constructors explicitly so that the executable check
does not depend on propositional extensionality in catch-all matchers. -/
def legal (pc : ℕ) : Instr → Bool
  | .halt => false
  | .randBit _ => false
  | .store _ r => (r == 21 && decide (0 < pc)) ||
      (r == 244 && decide (186 < pc) && decide (pc < 383))
  | .jmpPos _ t => decide (0 < pc) && (decide (186 < pc) || decide (t ≤ 186) || decide (383 ≤ t))
  | .const .. => true
  | .add .. => true
  | .sub .. => true
  | .mul .. => true
  | .ediv .. => true
  | .emod .. => true
  | .load .. => true

theorem legal_jump {pc r t : ℕ} (h : legal pc (.jmpPos r t) = true) :
    0 < pc ∧ (pc ≤ 186 → t ≤ 186 ∨ 383 ≤ t) := by
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem legal_store {pc p r : ℕ} (h : legal pc (.store p r) = true) :
    (r = 21 ∧ 0 < pc) ∨ (r = 244 ∧ 186 < pc ∧ pc < 383) := by
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

def readsWord (r : ℕ) : Instr → Bool
  | .add _ a b => r == a || r == b
  | .sub _ a b => r == a || r == b
  | .mul _ a b => r == a || r == b
  | .ediv _ a b => r == a || r == b
  | .const .. => false
  | .emod .. => false
  | .load .. => false
  | .store .. => false
  | .jmpPos .. => false
  | .randBit .. => false
  | .halt => false

private theorem reads_consumed {i : Instr} {r : ℕ} (h : readsWord r i = true) :
    consumed r i = true := by
  cases i <;> simp_all [readsWord, consumed, CenterRAM.uses]

def followed : Instr → Program → Bool
  | .load r _, op :: _ => readsWord r op
  | .load .., [] => false
  | .const .., _ => true
  | .add .., _ => true
  | .sub .., _ => true
  | .mul .., _ => true
  | .ediv .., _ => true
  | .emod .., _ => true
  | .store .., _ => true
  | .jmpPos .., _ => true
  | .randBit .., _ => true
  | .halt, _ => true

def checked : ℕ → Program → Bool
  | _, [] => true
  | pc, op :: tail => (seeds pc op && legal pc op) && followed op tail && checked (pc+1) tail

private theorem append_checked {a b : Program} {pc : ℕ}
    (ha : checked pc a = true) (hb : checked (pc+a.length) b = true) :
    checked pc (a ++ b) = true := by
  induction a generalizing pc with
  | nil => exact hb
  | cons i l ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true] at ha
    rw [List.cons_append, checked, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ha.1.1, ?_⟩, ih ha.2 ?_⟩
    · have h := ha.1.2
      cases i <;> first | rfl | (cases l <;> first | cases h | exact h)
    · rw [List.length_cons, show pc+(l.length+1) = pc+1+l.length by omega] at hb
      exact hb

private def Pass (pc : ℕ) (t : Text) := checked pc (fragment ctl (lowered t) pc) = true

private theorem pass_seq {pc : ℕ} {a b : Text} (ha : Pass pc a)
    (hb : Pass (pc+(lowered a).size) b) : Pass pc (.seq a b) := by
  change checked pc (fragment ctl (.seq (lowered a) (lowered b)) pc) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  apply append_checked ha
  rw [LinftySVP.Algorithm.Structured.fragment_length]
  exact hb

private theorem pass_loop {pc : ℕ} {r : Fin 256} {t : Text}
    (front : checked pc [.jmpPos r.val (pc+3), .const ctl 1,
      .jmpPos ctl (pc+(lowered t).size+5)] = true)
    (inner : Pass (pc+3) t)
    (back : checked (pc+3+(lowered t).size) [.const ctl 1, .jmpPos ctl pc] = true) :
    Pass pc (.whilePos r t) := by
  change checked pc (fragment ctl (.whilePos r.val (lowered t)) pc) = true
  rw [LinftySVP.Algorithm.Structured.fragment_whilePos, List.append_assoc]
  apply append_checked front
  apply append_checked inner
  rw [LinftySVP.Algorithm.Structured.fragment_length]
  exact back

private theorem late_direct {P : Program} {pc : ℕ} (late : 186 < pc)
    (h : P.all GaussRAM.direct = true) : checked pc P = true := by
  induction P generalizing pc with
  | nil => rfl
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [checked, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ih (by omega) h.2⟩
    · simp [seeds, show pc ≠ 0 by omega, late.ne']
    · have ok := h.1
      cases i <;> first | rfl | (solve | cases ok) | (simp [legal]; omega)
    · have ok := h.1
      cases i <;> first | rfl | cases ok

private theorem scalar_checked : Pass 103 ScalarLoop.text := by
  have setup : Pass 103 Setup.text := by rfl
  have read : Pass 192 Roll.rollText := by rfl
  have attempt : Pass 230 Attempt.text :=
    late_direct (by decide) (Attempt.direct_image _)
  apply pass_seq setup
  rw [Setup.text_size]
  apply pass_seq (by rfl)
  apply pass_loop (by rfl) _ (by rfl)
  apply pass_seq _ (by rfl)
  apply pass_seq read
  rw [Roll.rollText_size]
  exact attempt

theorem image_checked : checked 0 (image text) = true := by
  have center : Pass 27 CenterRAM.text := by rfl
  change Pass 0 text
  apply pass_seq (by rfl)
  apply pass_loop (by rfl) _ (by rfl)
  apply pass_seq (by rfl)
  apply pass_seq _ (by rfl)
  apply pass_seq center
  rw [CenterRAM.text_size]
  exact scalar_checked

variable {P : Program} {pc base r cells d : ℕ} {i : Instr} {s : State} {m : Memory}

theorem checked_fetch (ok : checked base P = true) (fetch : P[pc]? = some i) :
    (seeds (base+pc) i = true ∧ legal (base+pc) i = true) ∧ (∀ r a, i = .load r a →
      ∃ op, P[pc+1]? = some op ∧ consumed r op = true) := by
  induction P generalizing base pc with
  | nil => simp at fetch
  | cons op tail ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : op = i := Option.some.inj fetch
      refine ⟨ok.1.1, ?_⟩
      rintro r a rfl
      have use := ok.1.2
      cases tail with
      | nil => cases use
      | cons next rest => exact ⟨next, rfl, reads_consumed use⟩
    | succ pc =>
      rw [show base + pc.succ = base+1+pc by omega]
      exact ih ok.2 (pc := pc) fetch

theorem legal_step (ok : legal pc i = true) (live : s.halted = false)
    (fetch : P[s.pc]? = some (relocate base i)) :
    step P s = PMF.pure (deterministicState s (relocate base i)) := by
  apply step_deterministic P s _ live fetch
  · intro eq
    cases i <;> cases eq
    cases ok
  · intro j eq
    cases i <;> cases eq
    cases ok

theorem consumed_bits (use : consumed r i = true)
    (bound : InstructionBounds cells d m (relocate base i)) : bits (m r) ≤ d := by
  have ok : CenterRAM.uses r i = true ∨ ∃ a l b, i = .sub a l b ∧ (r = l ∨ r = b) := by
    cases i <;> first | exact .inl use | simp_all [consumed]
  rcases ok with ok | ⟨_, _, _, rfl, rfl | rfl⟩
  · exact CenterRAM.uses_bits (CenterRAM.uses_shift base ok) bound
  · exact bound.2.2.2.1
  · exact bound.2.2.2.2

#print axioms followed
#print axioms legal
#print axioms readsWord
#print axioms checked
#print axioms image_checked

end CVPRelease.ReverseRAM
