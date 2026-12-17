import ExactCVP.ReleaseCorrInit
import ExactCVP.ReleaseCorrBatch

/-! # Fixed correction pass and its three register transfers -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program Memory bits addressBits)
open LinftySVP.Algorithm.Structured (Op fragment)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open CorrInit (Config)
open CorrBatch (Rows Buffers Args)

variable {m n a q N : ℕ} {p : Config} {u : Memory} {W : Window}

/-- Additional physical ports on entry, just above the eight initializer ports. -/
structure Ports (a N q : ℕ) (u : Memory) : Prop where
  roots : u 108 = ↑a
  length : u 109 = ↑N
  dest : u 110 = ↑q

/-- Neither the previous point nor the output buffer has a data precondition. -/
structure Entry (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (a q : ℕ) (u : Memory) : Prop where
  raw : CorrInit.Raw p B t us u
  ports : Ports a R.length q u
  buffers : Buffers p.base a q R.length n
  roots : Rows u a R

/-- The zero-fill prologue leaves a literal zero in register 11. -/
def adapterOps : Ops :=
  [.add ⟨100, by decide⟩ ⟨108, by decide⟩ ⟨11, by decide⟩,
   .add ⟨101, by decide⟩ ⟨109, by decide⟩ ⟨11, by decide⟩,
   .add ⟨102, by decide⟩ ⟨110, by decide⟩ ⟨11, by decide⟩]

def adapterText : Text := block adapterOps
def adapter (e : ℕ) : Program := fragment ctl (lowered adapterText) e
def prepText : Text := .seq CorrInit.zeroText adapterText
def prepare (e : ℕ) : Program := CorrInit.zeroProgram e ++ adapter (e+58)

/-- Fall through to the one batch loop. All branch addresses use the host PC. -/
def program (e : ℕ) : Program := prepare e ++ CorrBatch.program (e+61)

def prepTicks (n : ℕ) := CorrInit.zeroTicks n + 3
def prepWrites (p : Config) (N n : ℕ) := CorrInit.zeroWrites p N n ∪ rg 100 3

theorem adapter_words (e : ℕ) :
    adapter e = [.add 100 108 11, .add 101 109 11, .add 102 110 11] := rfl

theorem prep_size : (lowered prepText).size = 61 := rfl
theorem prep_length (e : ℕ) : (prepare e).length = 61 := by
  rw [prepare, List.length_append, CorrInit.zero_length, adapter_words]
  rfl

theorem program_length (e : ℕ) : (program e).length = 234 := by
  rw [program, List.length_append, prep_length, CorrBatch.program_length]

theorem prep_ticks (n : ℕ) : prepTicks n = 16*n+104 := by
  rw [prepTicks, CorrInit.zero_ticks]

theorem prep_clean : RSA.Machine.Primitives.coinFree (lowered prepText) = true := rfl

theorem program_clean (e : ℕ) : (program e).all Pilot.Relay.oldClean = true := by
  rw [program, List.all_append, CorrBatch.program_clean]
  rfl

/-- Values at 108–110 are charged as operands. The count gets a width
independent of array extent, even for arbitrarily many empty rows. -/
theorem adapter_exact (ports : Ports a N q u) (zero : u 11 = 0)
    (room : 256 < W.hi) (src : a ≤ W.hi) (dst : q ≤ W.hi) (len : N.size ≤ W.width) :
    Edge.ExactRun W adapterText u (evalBlock adapterOps u) 3 (rg 100 3) ∧
    Args a N q (evalBlock adapterOps u) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word src
  have wq : addressBits q ≤ (W.env 0).width := address_word dst
  have wn : addressBits N ≤ (W.env 0).width := data_word (z := ↑N) len
  have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W adapterOps u := by
    simp [adapterOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ports.roots, ports.length, ports.dest, zero]
    omega
  have written : writesIn (rg 100 3) adapterOps u := by
    simp [adapterOps, writesIn, lower, Op.writeAddress]
  refine ⟨Edge.ExactRun.ofBlock _ safe written, ?_⟩
  constructor <;> simp [adapterOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    ports.roots, ports.length, ports.dest, zero]

theorem adapter_runs (ports : Ports a N q u) (zero : u 11 = 0)
    (room : 256 < W.hi) (src : a ≤ W.hi) (dst : q ≤ W.hi) (len : N.size ≤ W.width) :
    Runs W adapterText u 3 (rg 100 3) (Args a N q) := by
  obtain ⟨path, args⟩ := adapter_exact ports zero room src dst len
  exact path.runs args

#print axioms adapterOps
#print axioms adapterText
#print axioms adapter
#print axioms prepText
#print axioms prepare
#print axioms program
#print axioms program_clean
#print axioms adapter_runs

end CVPRelease.CorrPass
