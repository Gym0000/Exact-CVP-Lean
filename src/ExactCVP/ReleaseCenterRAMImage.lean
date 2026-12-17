import ExactCVP.ReleaseCenterRAMText

/-!
# Static properties of the center and normalization images

The library gives a conservative write set for normalization. We use
its execution and check the actual targets separately. The successor
of each load in the larger image consumes the loaded value, which will
also bound that value in the placed execution.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)

noncomputable def image (t : Text) : Program := fragment ctl (lowered t) 0

theorem image_at (base : ℕ) (t : Text) :
    fragment ctl (lowered t) base = (image t).map (relocate base) :=
  GaussRAM.fragment_shift base _ 0

/-- Check direct destinations against the fixed write set. -/
def writable (r : ℕ) : Bool :=
  decide (20 ≤ r ∧ r ≤ 28 ∨ r = 256 ∨ r = 30 ∨ r = 33 ∨ r = 36 ∨ r = 37 ∨
    r = 40 ∨ r = 222 ∨ r = 223)

def allowed : Instr → Bool
  | .const r _ | .add r _ _ | .sub r _ _ | .mul r _ _ | .ediv r _ _ | .emod r _ _
  | .load r _ => writable r
  | .jmpPos .. => true
  | _ => false

def uses (r : ℕ) : Instr → Bool
  | .add _ a b | .mul _ a b | .ediv _ a b => decide (r = a ∨ r = b)
  | _ => false

def follows : Instr → Program → Bool
  | .load r _, next :: _ => uses r next
  | .load .., [] => false
  | _, _ => true

def decoded : Program → Bool
  | [] => true
  | op :: tail => allowed op && follows op tail && decoded tail

theorem normalize_checked : decoded (image normalize) = true := rfl
theorem text_checked : decoded (image text) = true := rfl

variable {P : Program} {i : Instr} {base pc r a b : ℕ} {s : State}

theorem decoded_fetch (ok : decoded P = true) (fetch : P[pc]? = some i) :
    allowed i = true ∧ (∀ r p, i = .load r p →
      ∃ op, P[pc+1]? = some op ∧ uses r op = true) := by
  induction P generalizing pc with
  | nil => simp at fetch
  | cons op tail ih =>
    rw [decoded, Bool.and_eq_true, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : op = i := Option.some.inj fetch
      refine ⟨ok.1.1, ?_⟩
      rintro r p rfl
      have after := ok.1.2
      cases tail with
      | nil => cases after
      | cons next rest => exact ⟨next, rfl, after⟩
    | succ pc => exact ih ok.2 (pc := pc) fetch

theorem allowed_shift (base : ℕ) (h : allowed i = true) : allowed (relocate base i) = true := by
  cases i <;> exact h

theorem uses_shift (base : ℕ) (h : uses r i = true) : uses r (relocate base i) = true := by
  cases i <;> exact h

theorem uses_bits {m : Memory} (h : uses r i = true) (bnd : InstructionBounds a b m i) :
    bits (m r) ≤ b := by
  cases i <;> simp [uses, InstructionBounds] at h bnd
  all_goals rcases h with rfl | rfl <;> first | exact bnd.2.2.2.1 | exact bnd.2.2.2.2

theorem allowed_step (h : allowed i = true) (live : s.halted = false)
    (fetch : P[s.pc]? = some i) : step P s = PMF.pure (deterministicState s i) := by
  apply step_deterministic P s i live fetch
  · rintro rfl
    cases h
  · rintro _ rfl
    cases h

theorem allowed_target {m : Memory} (h : allowed i = true) (hit : writeTarget m i = some a) :
    a ∈ writes := by
  cases i <;> simp [allowed, writeTarget] at h hit
  all_goals subst a; exact mem_writes.mpr (of_decide_eq_true h)

theorem relocate_load {p : ℕ} (e : relocate base i = .load r p) : i = .load r p := by
  cases i <;> first | exact e | cases e

theorem relocated {Q : Program} (code : At P base (Q.map (relocate base)))
    (fetch : Q[pc]? = some i) :
    P[base+pc]? = some (relocate base i) ∧ pc < Q.length := by
  have pos : pc < Q.length := (List.getElem?_eq_some_iff.mp fetch).choose
  refine ⟨?_, pos⟩
  rw [code pc (by simpa using pos), List.getElem?_map, fetch]
  rfl

theorem placement_limit {t : Text} (code : At P pc (fragment ctl (lowered t) pc))
    (pos : 0 < (lowered t).size) : pc + (lowered t).size ≤ P.length := by
  have last : (lowered t).size - 1 < (fragment ctl (lowered t) pc).length := by
    rw [LinftySVP.Algorithm.Structured.fragment_length]
    omega
  have eq := code _ last
  rw [List.getElem?_eq_getElem last] at eq
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp eq
  omega

end CVPRelease.CenterRAM

