import ExactCVP.ReleaseColumnRAMTranspose

/-!
# From the public entry bank to the integer table

The source is register 208, immediately after the high dimension words.
The destination is register 206, immediately after the high rational pairs.
The price window is a proof parameter computed from the original wire.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open SafeStart (free initialWidth)
variable {m n p s L : ℕ} {v u : Memory} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule} {W : Window}

/-- All scratch and both complete tables fit below this exclusive end. -/
def frontier (L m n : ℕ) := free L m n + (m*n+m) + (m*n+m)

def window (L m n : ℕ) : Window := DenomRAM.window (frontier L m n) L

theorem free_eq (L m n : ℕ) : free L m n = SafeStart.a L + 2 + 2*(m*n+m) := by
  unfold free SafeStart.F₀ Input.fieldCount
  omega

theorem free_high (L m n : ℕ) : 257 < free L m n := by
  rw [free_eq]
  have := (SafeStart.beyond L).1
  omega

theorem layout (B : Basis m n) (t : Fin m → ℚ) :
    let L := (cvpBits B t).length
    Layout (window L m n) (free L m n) m n :=
  ⟨free_high .., le_rfl, (Wire.cvpBits_dimension_sizes B t).2⟩

theorem denom_layout (L m n : ℕ) :
    DenomRAM.Layout (window L m n) (SafeStart.a L+2) (free L m n) (m*n+m) := by
  have := (SafeStart.beyond L).1
  have eq := free_eq L m n
  refine ⟨by omega, free_high .., ?_, ?_, apart_disjoint (.inl eq.ge)⟩ <;>
    change _ ≤ free L m n + (m*n+m) + (m*n+m) <;> omega

theorem width_le_rank (c : Schedule) (n : ℕ) : initialWidth c n ≤ n := by
  unfold initialWidth
  split
  · exact Nat.div_le_self n 10
  · exact le_rfl

/-- This is exactly the memory portion of Ports.Loaded, including the
pointers written by the two alternative SafeStart prologues. -/
structure Entry (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (v : Memory) : Prop where
  ready : SafeStart.Ready c B t v
  pointers : SafeStart.Pointers (cvpBits B t).length m n (initialWidth c n) v

theorem entry_of_loaded {x : State} (h : Ports.Loaded c B t x) : Entry c B t x.mem :=
  ⟨h.ready, h.pointers⟩

/-- The snapshot at the first PC of the existing kernel. -/
structure Setup (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop where
  args : DenomRAM.Args (SafeStart.a (cvpBits B t).length + 2)
    (free (cvpBits B t).length m n) (m*n+m) u
  saved : u 219 = ↑(initialWidth c n)
  data : WordsAt u (SafeStart.a (cvpBits B t).length + 2) ((Input.fields B t).drop 2)

theorem Setup.actual (h : Setup c B t u) (entry : Entry c B t v) :
    DenomRAM.Args (v 208).toNat (v 206).toNat (m*n+m) u ∧ u 219 = v 210 ∧
    WordsAt u (v 208).toNat ((Input.fields B t).drop 2) := by
  rw [entry.pointers.matrix, entry.pointers.width, entry.ready.firstFree,
    Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨h.args, h.saved, h.data⟩

theorem descriptor_trace (entry : Entry c B t v) :
    ∃ u, Trace (window (cvpBits B t).length m n) (block descriptorOps) v u 6 descriptorWrites ∧
      Setup c B t u := by
  let L := (cvpBits B t).length
  let V := window L m n
  have lay : Layout V (free L m n) m n := layout B t
  have room := lay.room
  have hi := lay.stop
  have eq := free_eq L m n
  have one : bits (1 : ℤ) ≤ (V.env 0).width := address_word (i := 1) (by omega)
  have ww : addressBits (initialWidth c n) ≤ (V.env 0).width :=
    (Nat.size_le_size (width_le_rank c n)).trans (lay.rank.trans (env_width V))
  have wn : addressBits n ≤ (V.env 0).width := lay.rank.trans (env_width V)
  have wm : addressBits m ≤ (V.env 0).width := address_word (i := m) (by omega)
  have wp : addressBits (free L m n) ≤ (V.env 0).width :=
    address_word (i := free L m n) (by omega)
  have ws : bits ((SafeStart.a L : ℤ)+2) ≤ (V.env 0).width := by
    have bound : SafeStart.a L + 2 ≤ V.hi := by omega
    simpa using (show bits ((SafeStart.a L+2 : ℕ) : ℤ) ≤ _ from address_word bound)
  have wc : bits ((m : ℤ)*n) ≤ (V.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  dsimp only [L] at wp ws
  have safe : safeBlock V descriptorOps v := by
    simp [descriptorOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, entry.pointers.width, entry.pointers.matrix,
      entry.ready.rank, entry.ready.rows, entry.ready.firstFree, one, ww, wn, wm, wp, ws, wc]
    omega
  have wr : writesIn descriptorWrites descriptorOps v := by
    simp [descriptorOps, writesIn, Named.Op.lower, writeAddress, mem_descriptor]
  have path := Trace.ofBlock _ safe wr
  refine ⟨_, path, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · simp [descriptorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      entry.ready.rank, entry.ready.rows]
  · simp [descriptorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      entry.pointers.matrix]
  · simp [descriptorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      entry.ready.firstFree]
  · simp [descriptorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      entry.pointers.width]
  · intro i
    have := (SafeStart.beyond (cvpBits B t).length).1
    exact (path.frame _ (by rw [mem_descriptor]; omega)).trans
      (DenomRAM.parsed_tail entry.ready.table i)

/-- The actual two-pass trace, using total wire payload for the entire
product and every scaled cell. The two header words do not participate. -/
theorem kernel_trace (h : Setup c B t v) :
    let L := (cvpBits B t).length
    let p := free L m n
    let l := m*n+m
    ∃ u, Trace (window L m n) DenomRAM.denomText v u (DenomRAM.ticks l)
        (DenomRAM.writes p l) ∧ DenomRAM.Prepared B t p u := by
  intro L p l
  have lay := denom_layout L m n
  have input := DenomRAM.parsed_ready h.args h.data
  have wide := DenomRAM.wire_env (W := window L m n) B t le_rfl
  obtain ⟨u, path, out⟩ := DenomRAM.denom_exact lay input wide
  refine ⟨u, ⟨path, _, DenomRAM.journal_length ..,
    DenomRAM.denom_recorded lay input wide, ?_⟩, out.prepared⟩
  have le : (window L m n).width ≤ writeWidth (window L m n) := by
    have := env_width (window L m n)
    unfold writeWidth
    omega
  have addr : addressBits (window L m n).hi ≤ writeWidth (window L m n) := by
    have bound : addressBits (window L m n).hi ≤ ((window L m n).env 0).width :=
      address_word (i := (window L m n).hi) le_rfl
    unfold writeWidth
    omega
  exact DenomRAM.journal_small _ ((DenomRAM.public_payload B t).trans le)
    ((Nat.size_le_size lay.srcEnd).trans addr) ((Nat.size_le_size lay.dstEnd).trans addr)

#print axioms frontier
#print axioms window
#print axioms descriptor_trace
#print axioms kernel_trace
end CVPRelease.ColumnRAM
