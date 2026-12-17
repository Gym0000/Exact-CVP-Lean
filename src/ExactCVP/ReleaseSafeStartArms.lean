import ExactCVP.ReleaseSafeStartContinue

/-!
# Two concrete, returning solver prologues

Both compute the matrix and target pointers. The small-rank entry takes
the entire rank as its initial width. The main entry reads the scheduled
block size already computed by the rank gate. Neither solves CVP.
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

def armOps (r : Fin 256) : Ops :=
  [.const r[208] 2, .add r[208] r[203] r[208], .add r[209] r[204] r[204],
   .sub r[209] r[206] r[209], .const r[210] 0, .add r[210] r[210] r]

def mainArm : Text := block (armOps r[37])
def smallArm : Text := block (armOps r[200])
def armWrites : Finset ℕ := rg 208 3

/-- A fixed concrete image. The two entries are 186 and 178, and both
return live to 192. Schedule literals are the only program parameters. -/
def fixed (c : Schedule) : Program := program c mainArm smallArm

theorem fixed_length (c : Schedule) : (fixed c).length = 192 :=
  code_length 0 c mainArm smallArm

theorem fixed_deterministic (c : Schedule) : (fixed c).all Pilot.Relay.oldClean = true := by
  rw [fixed, program, List.all_append, List.all_append,
    show Input.loader.all Pilot.Relay.oldClean = true from Input.code_clean 0]
  rfl

def initialWidth (c : Schedule) (n : ℕ) := if Regime.main c n then CVP.Parameters.block n else n

variable {m n k L d : ℕ} {P : Program} {s z v : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule} {w : Window} {u : Memory} {r : Fin 256}

structure Pointers (L m n d : ℕ) (u : Memory) : Prop where
  matrix : u 208 = ↑(a L+2)
  target : u 209 = ↑(a L+2+2*(m*n))
  width : u 210 = ↑d

theorem arm_trace (reg : r.val < 208) (value : u r.val = ↑d)
    (h : Registers c L m n u) (room : free L m n ≤ w.hi) (wide : d.size ≤ w.width) :
    Trace w armWrites (block (armOps r)) u (evalBlock (armOps r) u) 6 ∧
      Pointers L m n d (evalBlock (armOps r) u) := by
  have hi := (beyond L).1
  have large : a L + 2 + 2*m ≤ free L m n := by unfold free F₀ Input.fieldCount; omega
  have ptr := Nat.size_le_size (show a L ≤ w.hi by omega)
  have dim := Nat.size_le_size (show m ≤ w.hi by omega)
  have last := Nat.size_le_size room
  have roomBits : w.hi.size ≤ (w.env 0).width := address_word (i := w.hi) le_rfl
  have enough : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have two : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  have twice : bits ((m : ℤ) + m) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have n8 : r.val ≠ 208 := by omega
  have n9 : r.val ≠ 209 := by omega
  have n0 : r.val ≠ 210 := by omega
  have safe : safeBlock w (armOps r) u := by
    simp [armOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      LinftySVP.Algorithm.Structured.Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, h.base, h.rows, h.firstFree,
      n8, n9, n0, value, zero, two, twice, addressBits, FasterSVP.RAM.bitsN]
    omega
  have wr : writesIn armWrites (armOps r) u := by
    simp [armOps, writesIn, armWrites, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨⟨Steps.block _ safe, evalBlock_frame wr, prefixIn_block _ safe wr⟩, ?_⟩
  constructor <;>
    simp [armOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      h.base, h.rows, h.firstFree, free, F₀, Input.fieldCount, n8, n9, n0, value]
  omega

theorem selected_trace (h : Ready c B t u) :
    ∃ v, Trace (inputWindow c B t) armWrites (if Regime.main c n then mainArm else smallArm)
      u v 6 ∧ Pointers (cvpBits B t).length m n (initialWidth c n) v := by
  have wide : n.size ≤ (inputWindow c B t).width := by
    rw [input_width]
    have := (Wire.cvpBits_dimension_sizes B t).2
    omega
  unfold initialWidth
  split
  · rename_i pass
    have le := Nat.div_le_self n 10
    exact ⟨_, arm_trace (r := r[37]) (by decide) (h.branch.accepted pass).blockSize
      h.toRegisters (input_room c B t).ge ((Nat.size_le_size le).trans wide)⟩
  · exact ⟨_, arm_trace (r := r[200]) (by decide) h.rank h.toRegisters (input_room c B t).ge wide⟩

theorem selected_runs (h : Ready c B t u) :
    Runs (inputWindow c B t) (if Regime.main c n then mainArm else smallArm)
      u 6 armWrites (Pointers (cvpBits B t).length m n (initialWidth c n)) := by
  obtain ⟨v, path, out⟩ := selected_trace h
  exact ⟨v, 6, path.steps, le_rfl, out, path.frame, path.writes⟩

/-- All exported fields, parameters, words and the entire zero tail survive
both prologues, including the false arm's final control write. -/
theorem Ready.after_arm {v : Memory} (h : Ready c B t u)
    (fr : SameOutside (insert ctl armWrites) u v) : Ready c B t v := by
  have keep (i : ℕ) (hi : i < 208 ∨ 256 < i) : v i = u i := by
    apply fr
    simp only [armWrites, Finset.mem_insert, mem_rg, show ctl = 256 from rfl]
    omega
  have far := (beyond (cvpBits B t).length).1
  refine ⟨⟨⟨(keep _ (by decide)).trans h.rank, (keep _ (by decide)).trans h.divisor,
    (keep _ (by decide)).trans h.savings, (keep _ (by decide)).trans h.base,
    (keep _ (by decide)).trans h.rows, (keep _ (by decide)).trans h.length,
    (keep _ (by decide)).trans h.firstFree, (keep _ (by decide)).trans h.count⟩,
    fun i => (keep _ (by omega)).trans (h.table i)⟩, ⟨(keep _ (by decide)).trans h.branch.flag,
    fun pos => (h.branch.positive pos).frame fr ?_⟩, ?_⟩
  · intro i lo hi
    simp only [armWrites, Finset.mem_insert, mem_rg, show ctl = 256 from rfl]
    omega
  · intro i hi
    exact (keep i (by unfold free F₀ at hi; omega)).trans (h.clean i hi)

theorem Pointers.control (h : Pointers L m n d u) : Pointers L m n d (u.update 256 1) :=
  ⟨by simp [Finsupp.update_apply, h.matrix], by simp [Finsupp.update_apply, h.target],
   by simp [Finsupp.update_apply, h.width]⟩

theorem Entry.prologues (h : Entry P s z c B t mainArm smallArm k) :
    ∃ v, Continued (inputWindow c B t) (insert ctl armWrites) P z v (s.pc+192)
        (joinTicks (Regime.main c n) 6) ∧
      run P (k + joinTicks (Regime.main c n) 6) s = PMF.pure v ∧ Ready c B t v.mem ∧
      Pointers (cvpBits B t).length m n (initialWidth c n) v.mem := by
  have room : ctl < (inputWindow c B t).hi :=
    lt_of_lt_of_le (show 256 < 258 by decide) (fits_input c B t).high
  obtain ⟨_, trace, ptrs⟩ := selected_trace h.ready
  obtain ⟨v, path, mem⟩ := h.then_trace room trace
  refine ⟨v, path, (h.resume _).trans path.span.run, h.ready.after_arm path.frame, ?_⟩
  rw [mem]
  split
  · exact ptrs
  · exact ptrs.control

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.mainArm
#print axioms CVPRelease.SafeStart.smallArm
#print axioms CVPRelease.SafeStart.fixed
#print axioms CVPRelease.SafeStart.fixed_deterministic
#print axioms CVPRelease.SafeStart.selected_runs
#print axioms CVPRelease.SafeStart.Entry.prologues
