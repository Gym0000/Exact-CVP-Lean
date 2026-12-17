import ExactCVP.ReleaseSafeStartTable

/-!
# Publishing the input registers after relocation

The loads obtain both dimensions from the high table. The length comes
from register 6, even when the old bit header lies inside the shared bank.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open RSA.RAM.Lib.Build (Trace)

variable {m n L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {c : Schedule} {u v : Memory}
  {w : Window}

/-- Only the newly installed headers, two cursors, stop and constants are read. -/
structure PublishInput (L m n : ℕ) (u : Memory) : Prop extends Counters L u where
  zero : u 11 = 0
  ptr : u 13 = ↑(a L)
  last : u 14 = ↑(free L m n)
  rows : u (a L) = ↑m
  rank : u (a L + 1) = ↑n

theorem Cursor.publish (h : Cursor L (Input.fields B t) (Input.fields B t).length u) :
    PublishInput L m n u := by
  obtain ⟨rows, rank⟩ := high_header h.table
  refine ⟨h.toCounters, by rw [h.left]; simp, h.base, ?_, rows, rank⟩
  rw [h.dest, Input.fields_length]
  rfl

theorem publish_written (c : Schedule) (u : Memory) : writesIn publishWrites (publishOps c) u := by
  simp [publishWrites, publishOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]

theorem publish_safe (h : PublishInput L m n u) (room : free L m n ≤ w.hi)
    (rowBits : m.size ≤ w.width) (rankBits : n.size ≤ w.width)
    (qBits : c.q.size ≤ w.width) (hBits : c.h.size ≤ w.width) :
    safeBlock w (publishOps c) u := by
  have far := (beyond L).1
  have top : a L + 2 ≤ free L m n := by unfold free F₀ Input.fieldCount; omega
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have lit : bits (33 : ℤ) ≤ (w.env 0).width := address_word (i := 33) (by omega)
  have first : addressBits (a L) ≤ (w.env 0).width := address_word (i := a L) (by omega)
  have last : addressBits (free L m n) ≤ (w.env 0).width := address_word room
  have second : bits ((a L : ℤ) + 1) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have stop : bits (33 * (L : ℤ)) ≤ (w.env 0).width := by
    have bound := address_word (w := w) (i := 33*L) (by unfold a at top; omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at bound
    exact bound
  have data : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  have n200 : a L + 1 ≠ 200 := by omega
  have n204 : a L + 1 ≠ 204 := by omega
  simp [publishOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    memoryAddresses, operands, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, h.ptr, h.zero, h.last, h.one,
    h.stop, h.rows, h.rank, show ((a L : ℤ) + 1).toNat = a L+1 by omega, n200, n204,
    one, zero, lit, second, stop, addressBits, FasterSVP.RAM.bitsN]
  change (a L).size ≤ _ at first
  change (free L m n).size ≤ _ at last
  omega

theorem publish_eval (c : Schedule) (h : PublishInput L m n u) :
    Registers c L m n (evalBlock (publishOps c) u) := by
  have far := (beyond L).1
  have n200 : a L + 1 ≠ 200 := by omega
  have n204 : a L + 1 ≠ 204 := by omega
  constructor <;>
    simp [publishOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      h.ptr, h.zero, h.last, h.one, h.stop, h.rows, h.rank,
      show ((a L : ℤ) + 1).toNat = a L+1 by omega, n200, n204, free, F₀]

/-- Abbreviations for the proof indices of all stages after the loader. -/
abbrev inputWindow (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) : Window :=
  window c (cvpBits B t).length (Input.fields B t).length

abbrev Moved (B : Basis m n) (t : Fin m → ℚ) :=
  Cursor (cvpBits B t).length (Input.fields B t) (Input.fields B t).length

theorem input_room (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) :
    (inputWindow c B t).hi = free (cvpBits B t).length m n := free_eq B t _

theorem input_width (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) :
    (inputWindow c B t).width = 8*(cvpBits B t).length + c.q.size + c.h.size + 32 := by
  simp only [inputWindow, window, ScalarBounds.bits_eq_size]

theorem branch_width (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) :
    Branch.width n c.q ≤ ((inputWindow c B t).env 0).width := by
  have := (Wire.cvpBits_dimension_sizes B t).2
  rw [Branch.width_eq, Window.env]
  simp only [input_width]
  omega

theorem publish_trace (c : Schedule) (h : Moved B t u) :
    Trace (inputWindow c B t) publishWrites (publishText c) u
      (evalBlock (publishOps c) u) 10 ∧ Prepared c B t (evalBlock (publishOps c) u) := by
  have dims := Wire.cvpBits_dimension_sizes B t
  have safe : safeBlock (inputWindow c B t) (publishOps c) u :=
    publish_safe h.publish (input_room c B t).ge (by rw [input_width]; omega)
      (by rw [input_width]; omega) (by rw [input_width]; omega) (by rw [input_width]; omega)
  have wr := publish_written c u
  have fr := evalBlock_frame wr
  refine ⟨⟨Steps.block _ safe, fr, prefixIn_block _ safe wr⟩,
    publish_eval c h.publish, fun i => (fr _ ?_).trans (h.table i)⟩
  have := (beyond (cvpBits B t).length).1
  rw [publishWrites, mem_rg]
  omega

theorem publish_runs (c : Schedule) (h : Moved B t u) :
    Runs (inputWindow c B t) (publishText c) u 10 publishWrites (Prepared c B t) := by
  obtain ⟨path, value⟩ := publish_trace c h
  exact ⟨_, 10, path.steps, le_rfl, value, path.frame, path.writes⟩

/-- Library contract up to and including the arithmetic test, before dispatch. -/
theorem branch_runs (qmin : 100000 ≤ c.q) (h : Moved B t u) :
    Runs (inputWindow c B t) (.seq (publishText c) Branch.branchText) u
      (10 + Branch.ticks n) (publishWrites ∪ Branch.writes)
      (fun y => Prepared c B t y ∧ Branch.Result c n y) := by
  apply (publish_runs c h).seq
  intro x _ ready
  have hi := (fits_input c B t).high
  apply (Branch.branch_run (W := inputWindow c B t) (by unfold inputWindow; omega)
    (branch_width c B t) qmin ready.rank ready.divisor).result
  exact fun _ fr val => ⟨ready.keep fr, val⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.publish_trace
#print axioms CVPRelease.SafeStart.publish_runs
#print axioms CVPRelease.SafeStart.branch_runs
