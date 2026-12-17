import ExactCVP.ReleaseCorrectionRun

/-!
# Structured transfers between register 28 and the saved header

The scorer uses both 28 and 29. The reusable caller spills 28 at offset 9,
copies it to offset 8, calls the resident code, then reloads 28. All three
transfers are instances of one fixed four-instruction block.
-/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose (Runs address_word data_word)
open RSA.RAM.Lib (PrefixIn)

def ops (load : Bool) (off : ℕ) : Ops :=
  [.add ⟨4, by decide⟩ ⟨26, by decide⟩ ⟨27, by decide⟩,
   .const ⟨5, by decide⟩ ↑off,
   .add ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩,
   if load then .load ⟨28, by decide⟩ ⟨4, by decide⟩
   else .store ⟨4, by decide⟩ ⟨28, by decide⟩]

def transfer (load : Bool) (off : ℕ) : Text := block (ops load off)
def refill : Text := transfer false 8
def save : Text := transfer false 9
def restore : Text := transfer true 9

/-- Literal old RAM encoding of the compiled block. -/
def part (load : Bool) (off : ℕ) : Program :=
  [.add 4 26 27, .const 5 ↑off, .add 4 4 5, if load then .load 28 4 else .store 4 28]

theorem part_eq (load : Bool) (off e : ℕ) :
    part load off = fragment ctl (lowered (transfer load off)) e := by cases load <;> rfl

theorem transfer_clean (load : Bool) (off : ℕ) :
    RSA.Machine.Primitives.coinFree (lowered (transfer load off)) = true := by cases load <;> rfl

@[simp] theorem transfer_size (load : Bool) (off : ℕ) :
    (lowered (transfer load off)).size = 4 := by cases load <;> rfl

def once (e : ℕ) : Program := part false 8 ++ code (e+4)

/-- The spill slot can contain any signed word on entry. -/
def caller (e : ℕ) : Program := part false 9 ++ once (e+4) ++ part true 9

@[simp] theorem once_length (e : ℕ) : (once e).length = 124 := rfl
@[simp] theorem caller_length (e : ℕ) : (caller e).length = 132 := by simp [caller, part]
theorem caller_clean (e : ℕ) : (caller e).all Pilot.Relay.oldClean = true := by
  simp [caller, once, code_clean, part, Pilot.Relay.oldClean]

def window (cp cap : ℕ) : Window := ⟨258, cp, cap.size, by decide⟩
def writes (load : Bool) (a : ℕ) : Finset ℕ := {4,5,if load then 28 else a}

variable {base N cap cp off : ℕ} {u : Memory} {load : Bool}

structure Ports (base N cap off : ℕ) (load : Bool) (u : Memory) : Prop where
  low : 30 ≤ base
  table : u 26 = ↑base
  length : u 27 = ↑N
  src : u (if load then base+N+off else 28) = ↑cap

private theorem safe (h : Ports base N cap off load u) (fit : base+N+off < cp) :
    safeBlock (window cp cap) (ops load off) u := by
  let w := window cp cap
  have lo := h.low
  have high : w.hi = cp := rfl
  have sm (a : ℕ) (ha : a ≤ cp) : bits (↑a) ≤ (w.env 0).width :=
    address_word (w := w) (by rw [high]; exact ha)
  have a := sm base (by omega)
  have b := sm N (by omega)
  have c := sm (base+N) (by omega)
  have d := sm off (by omega)
  have e := sm (base+N+off) fit.le
  have f : bits (↑cap) ≤ (w.env 0).width := data_word (w := w) (show bits (↑cap) ≤ cap.size from le_rfl)
  have src := h.src
  change safeBlock w _ _
  cases load <;>
    simp [ops, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.table, h.length] at src ⊢
  all_goals
    simp (disch := omega) only [← Nat.cast_add, Int.toNat_natCast, ite_eq_right, src, high]
    (repeat' apply And.intro) <;> first | assumption | omega

private theorem footprint (h : Ports base N cap off load u) :
    writesIn (writes load (base+N+off)) (ops load off) u := by
  cases load <;>
    simp [ops, writes, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, h.table, h.length]
  omega

/-- Exact steps, including a placement-independent write prefix. -/
theorem transfer_runs (h : Ports base N cap off load u) (fit : base+N+off < cp) :
    Runs (window cp cap) (transfer load off) u 4 (writes load (base+N+off))
      (fun v => v (if load then 28 else base+N+off) = ↑cap) := by
  have := h.low
  refine Runs.block (ops load off) (safe h fit) (footprint h) ?_
  have src := h.src
  cases load <;>
    simp [ops, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      h.table, h.length] at src ⊢ <;>
      simp (disch := omega) only [← Nat.cast_add, Int.toNat_natCast, ite_eq_right, ↓reduceIte, src]

theorem refill_runs (h : Ports base N cap 8 false u) (fit : base+N+8 < cp) :
    Runs (window cp cap) refill u 4 {4,5,base+N+8} (fun v => v (base+N+8) = ↑cap) :=
  transfer_runs h fit

end CVPRelease.Correction

#print axioms CVPRelease.Correction.refill
#print axioms CVPRelease.Correction.save
#print axioms CVPRelease.Correction.restore
#print axioms CVPRelease.Correction.once
#print axioms CVPRelease.Correction.caller
#print axioms CVPRelease.Correction.transfer_runs
