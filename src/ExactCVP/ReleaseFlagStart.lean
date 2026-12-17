import ExactCVP.ReleaseFlagLayout

/-!
# Physical entry to the projected SVP loop

The direct block snapshots the column return bank in 240–255 before handing
211, 214 and 126 to the identity writer. In particular, it saves 215 before
the writer reuses that cell. The only indirect instructions are the stores
of the change matrix. All dimensions and locations are read at run time.

Use `placed` for the PC 261 handoff, `placed_at` to obtain a `Placed`
certificate at any embedding, and `fixed_run` to start at the public bits.
The 20-instruction block calls the 17-instruction writer at PC 281 in
the public image. The prologue returns at PC 298 after 28 + 10 n² ticks.
-/

namespace CVPRelease.FlagStart

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open SafeStart (free)
open FlagLayout (initial)
open ScoreRAM (Traced stores)

/-- Copy from the column bank using a zero installed by this block. The
only arithmetic on the pointers adds the square of the rank to the base. -/
def headerOps : Ops :=
  [.const ⟨255, by decide⟩ 0,
   .const ⟨254, by decide⟩ 1,
   .add ⟨240, by decide⟩ ⟨200, by decide⟩ ⟨255, by decide⟩,
   .add ⟨241, by decide⟩ ⟨204, by decide⟩ ⟨255, by decide⟩,
   .add ⟨242, by decide⟩ ⟨205, by decide⟩ ⟨255, by decide⟩,
   .add ⟨243, by decide⟩ ⟨220, by decide⟩ ⟨255, by decide⟩,
   .add ⟨244, by decide⟩ ⟨215, by decide⟩ ⟨255, by decide⟩,
   .add ⟨245, by decide⟩ ⟨217, by decide⟩ ⟨255, by decide⟩,
   .mul ⟨246, by decide⟩ ⟨200, by decide⟩ ⟨200, by decide⟩,
   .add ⟨246, by decide⟩ ⟨217, by decide⟩ ⟨246, by decide⟩,
   .const ⟨247, by decide⟩ 0,
   .add ⟨248, by decide⟩ ⟨200, by decide⟩ ⟨255, by decide⟩,
   .add ⟨249, by decide⟩ ⟨30, by decide⟩ ⟨255, by decide⟩,
   .add ⟨250, by decide⟩ ⟨203, by decide⟩ ⟨255, by decide⟩,
   .add ⟨251, by decide⟩ ⟨201, by decide⟩ ⟨255, by decide⟩,
   .add ⟨252, by decide⟩ ⟨202, by decide⟩ ⟨255, by decide⟩,
   .add ⟨253, by decide⟩ ⟨219, by decide⟩ ⟨255, by decide⟩,
   .add ⟨211, by decide⟩ ⟨200, by decide⟩ ⟨255, by decide⟩,
   .add ⟨214, by decide⟩ ⟨217, by decide⟩ ⟨255, by decide⟩,
   .const ⟨126, by decide⟩ 0]

def text : Text := .seq (block headerOps) ShortestRAM.unitsText

/-- Relocatable, with the return PC immediately past the final back edge. -/
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem coin_free : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

theorem size : (lowered text).size = 37 := rfl

theorem code_length (pc : ℕ) : (code pc).length = 37 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

def ticks (n : ℕ) : ℕ := 20 + ShortestRAM.unitsTicks n

theorem ticks_eq (n : ℕ) : ticks n = 10*(n*n) + 28 := by
  unfold ticks ShortestRAM.unitsTicks
  omega

def headerWrites : Finset ℕ := rg 240 16 ∪ {126,211,214}

def writes (a n : ℕ) : Finset ℕ := headerWrites ∪ ShortestRAM.unitsWrites a n

theorem mem_writes {i a n : ℕ} :
    i ∈ writes a n ↔ (120 ≤ i ∧ i ≤ 126) ∨ i = 211 ∨ i = 214 ∨ i = 215 ∨
      (240 ≤ i ∧ i ≤ 256) ∨ (a ≤ i ∧ i < a+n*n) := by
  simp only [writes, headerWrites, Finset.mem_union, mem_rg, Finset.mem_insert,
    Finset.mem_singleton, ShortestRAM.mem_unitsWrites]
  omega

/-- The log has an entry for every tick, including the direct header writes. -/
def log (a n : ℕ) : Edge.Log := List.replicate 20 none ++ ShortestRAM.unitsLog a n

theorem stores_exact (a n : ℕ) :
    stores (log a n) = List.ofFn (fun j : Fin (n*n) =>
      (a+j.val, ShortestRAM.indicator n j.val)) := by
  rw [log, ScoreRAM.stores_append, ShortestRAM.units_order]
  rfl

/-- A price window for the relocated text. It is independent of scratch
contents and uses the two binary schedule widths for the direct copies. -/
def window (c : Schedule) (L m n : ℕ) : Window :=
  DenomRAM.window (ColumnRAM.frontier L m n + n*n) (L + ScalarBounds.bits c.q + ScalarBounds.bits c.h)

theorem layout (L m n : ℕ) : FlagLayout.Layout L m n (initial L m n) := by
  have high := ColumnRAM.free_high L m n
  unfold initial ColumnRAM.frontier
  constructor <;> simp only [Nat.mul_comm n m] <;> omega

#print axioms headerOps
#print axioms text
#print axioms code
#print axioms coin_free
#print axioms size
#print axioms code_length
#print axioms ticks
#print axioms ticks_eq
#print axioms headerWrites
#print axioms writes
#print axioms mem_writes
#print axioms log
#print axioms stores_exact
#print axioms window
#print axioms layout

variable {m n L a j : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
  {before u v : Memory} {H : Program} {s z : State}

/-- The memory part of the column handoff, with the positions fixed by the wire. -/
abbrev Entry (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (before u : Memory) :=
  let p := free (cvpBits A t).length m n
  ColumnRAM.Result c A t before p (p+(m*n+m)) u

/-- All reads, including the temporary square, fit the pricing window.
The old contents of every destination are immaterial. -/
theorem header_safe (h : Entry c A t before u) :
    safeBlock (window c (cvpBits A t).length m n) headerOps u := by
  let L := (cvpBits A t).length
  let W := window c L m n
  have cap : W.hi = free L m n + (m*n+m) + (m*n+m) + n*n := rfl
  have high := ColumnRAM.free_high L m n
  have src := ColumnRAM.free_eq L m n
  have len : L ≤ SafeStart.a L := by unfold SafeStart.a; omega
  have rank := Nat.le_mul_self n
  have bound : W.width = L + c.q.size + c.h.size := by
    simp only [W, window, DenomRAM.window, ScalarBounds.bits_eq_size]
  have r := h.protectedInput.input
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wn : bits (u 200) ≤ (W.env 0).width := by rw [r.rank]; exact address_word (by omega)
  have wm : bits (u 204) ≤ (W.env 0).width := by rw [r.rows]; exact address_word (by omega)
  have wl : bits (u 205) ≤ (W.env 0).width := by
    rw [r.length]; exact address_word (i := L) (by omega)
  have wd : bits (u 220) ≤ (W.env 0).width :=
    data_word (h.prepared.width.1.trans (show L ≤ W.width by omega))
  have wc : bits (u 215) ≤ (W.env 0).width := by
    rw [h.pointers.columns]; exact address_word (i := free L m n + (m*n+m)) (by omega)
  have wf : bits (u 217) ≤ (W.env 0).width := by
    rw [h.pointers.next]; exact address_word (i := ColumnRAM.frontier L m n) (Nat.le_add_right ..)
  have wsq : bits (u 200 * u 200) ≤ (W.env 0).width := by
    rw [r.rank, ← Nat.cast_mul]; exact address_word (by omega)
  have wb : bits (u 30) ≤ (W.env 0).width := by
    rw [h.protectedInput.branch.flag]
    cases Regime.main c n
    · exact zero
    · exact one
  have wa : bits (u 203) ≤ (W.env 0).width := by
    rw [r.base]; exact address_word (i := SafeStart.a L) (by omega)
  have wq : bits (u 201) ≤ (W.env 0).width := by
    rw [r.divisor]; exact data_word (show c.q.size ≤ W.width by omega)
  have wh : bits (u 202) ≤ (W.env 0).width := by
    rw [r.savings]; exact data_word (show c.h.size ≤ W.width by omega)
  have ww : bits (u 219) ≤ (W.env 0).width := by
    rw [h.selected]; exact address_word ((ColumnRAM.width_le_rank c n).trans (by omega))
  change safeBlock W headerOps u
  simp [headerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
    operands, Finsupp.update_apply, zero, one, wn, wm, wl, wd, wc, wf, wsq, wb, wa, wq, wh, ww]
  omega

theorem header_trace (h : Entry c A t before u) :
    Traced (window c (cvpBits A t).length m n) (block headerOps) u (evalBlock headerOps u)
      20 headerWrites (List.replicate 20 none) := by
  have wr : writesIn headerWrites headerOps u := by
    simp [headerOps, headerWrites, writesIn, Named.Op.lower, writeAddress]
  refine ⟨Edge.ExactRun.ofBlock _ (header_safe h) wr, rfl, ?_⟩
  exact Edge.Observed.ops headerOps (by simp [headerOps, Named.Op.lower]) rfl

/-- The full loop header and the three arguments at the writer's entry. -/
structure Installed (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (v : Memory) : Prop where
  header : FlagLayout.Header c (cvpBits A t).length m n (Twice.inputDen A t)
    (initial (cvpBits A t).length m n) 0 v
  rank : v 211 = (n : ℤ)
  base : v 214 = (ColumnRAM.frontier (cvpBits A t).length m n : ℤ)
  count : v 126 = 0

theorem header_eval (h : Entry c A t before u) : Installed c A t (evalBlock headerOps u) := by
  have r := h.protectedInput.input
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    simp [headerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      r.rank, r.rows, r.length, r.base, r.divisor, r.savings, h.prepared.common,
      h.pointers.columns, h.pointers.next, h.protectedInput.branch.flag, h.selected,
      initial, ColumnRAM.frontier]

#print axioms header_safe
#print axioms header_trace
#print axioms header_eval

/-- All views of the old high bank survive even a partial execution. Only
the old zero tail is shortened, by exactly the size of the new matrix. -/
structure Preserved (A : Basis m n) (t : Fin m → ℚ) (v : Memory) : Prop where
  original : WordsAt v (SafeStart.a (cvpBits A t).length) (Input.fields A t)
  scores : Edge.TableAt v (free (cvpBits A t).length m n) (Twice.prepare A t t 0).matrix
  target : Edge.RowAt v (free (cvpBits A t).length m n + m*n) (GramScale.rhs A t)
  columns : Edge.TableAt v (initial (cvpBits A t).length m n).cols (GramScale.columns A t)
  rhs : Edge.RowAt v ((initial (cvpBits A t).length m n).cols + n*m) (GramScale.rhs A t)
  clean : Guest.Clean (initial (cvpBits A t).length m n).free v

theorem preserve (h : Entry c A t before u)
    (fr : SameOutside (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) u v) :
    Preserved A t v := by
  let L := (cvpBits A t).length
  let p := free L m n
  let q := p + (m*n+m)
  have high : 257 < p := ColumnRAM.free_high ..
  have low := (SafeStart.beyond L).1
  have stop : ColumnRAM.frontier L m n = q + (m*n+m) := rfl
  have frame : SameOutside (writes (ColumnRAM.frontier L m n) n) u v := fr
  have stay (i : ℕ) (lo : 257 ≤ i) (hi : i < q + (m*n+m)) : v i = u i := by
    apply frame
    rw [mem_writes]
    omega
  have endFields : SafeStart.a L + (Input.fields A t).length = p :=
    SafeStart.free_eq A t L
  have qeq : q = p + (m*n+m) := rfl
  have flip := Nat.mul_comm n m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (stay (SafeStart.a L + i.val) (by omega) (by omega)).trans
      (h.protectedInput.input.table i)
  · intro i j
    have := Edge.flat_bound i j
    exact (stay (p + i.val*n + j.val) (by omega) (by omega)).trans (h.prepared.matrix t 0 i j)
  · intro i
    exact (stay (p + m*n + i.val) (by omega) (by omega)).trans (h.prepared.left i)
  · intro i j
    have := Edge.flat_bound i j
    exact (stay (q + i.val*m + j.val) (by omega) (by omega)).trans (h.columns i j)
  · intro i
    exact (stay (q + n*m + i.val) (by omega) (by omega)).trans (h.rhs i)
  · intro i hi
    change q + (m*n+m) + n*n ≤ i at hi
    have hv : i ∉ writes (ColumnRAM.frontier L m n) n := by rw [mem_writes]; omega
    exact (fr i hv).trans (h.clean i (show q + (m*n+m) ≤ i by omega))

/-- The decoded input is unconditional. If the relocated tags are present
as well, every one of them survives, including the header at 127 when
both dimensions vanish. -/
theorem saved_tape (ind : LinearIndependent ℚ A.col)
    (fr : SameOutside (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) u v)
    (saved : CVPBase.RAM.Relocate.Saved (cvpBits A t) u) :
    CVPBase.RAM.Relocate.Saved (cvpBits A t) v := by
  have len := SafeStart.tape_length A t (SafeStart.shape_of_independent ind)
  have keep (i : ℕ) (lo : CVPBase.RAM.Relocate.base (cvpBits A t).length - 1 ≤ i)
      (hi : i < CVPBase.RAM.Relocate.base (cvpBits A t).length + (cvpBits A t).length) :
      v i = u i := by
    apply fr
    rw [mem_writes, ColumnRAM.frontier, ColumnRAM.free_eq, SafeStart.a]
    unfold CVPBase.RAM.Relocate.base at lo hi
    omega
  exact ⟨(keep _ le_rfl (by omega)).trans saved.header,
    fun i => (keep _ (by omega) (by omega)).trans (saved.tag i)⟩

theorem Installed.keep (h : Installed c A t u)
    (fr : SameOutside (ShortestRAM.unitsWrites (ColumnRAM.frontier (cvpBits A t).length m n) n)
      u v) : Installed c A t v := by
  have high : 258 ≤ ColumnRAM.frontier (cvpBits A t).length m n :=
    (layout _ _ _).changeHigh
  have bank (i : ℕ) (lo : 240 ≤ i) (hi : i ≤ 255) : v i = u i :=
    fr i (by rw [ShortestRAM.mem_unitsWrites]; omega)
  have b := h.header
  exact ⟨⟨(bank 240 le_rfl (by decide)).trans b.rank,
    (bank 241 (by decide) (by decide)).trans b.rows,
    (bank 242 (by decide) (by decide)).trans b.length,
    (bank 243 (by decide) (by decide)).trans b.den,
    (bank 244 (by decide) (by decide)).trans b.cols,
    (bank 245 (by decide) (by decide)).trans b.change,
    (bank 246 (by decide) (by decide)).trans b.next,
    (bank 247 (by decide) (by decide)).trans b.index,
    (bank 248 (by decide) (by decide)).trans b.left,
    (bank 249 (by decide) (by decide)).trans b.main,
    (bank 250 (by decide) (by decide)).trans b.source,
    (bank 251 (by decide) (by decide)).trans b.divisor,
    (bank 252 (by decide) (by decide)).trans b.saving,
    (bank 253 (by decide) (by decide)).trans b.width,
    (bank 254 (by decide) (by decide)).trans b.one,
    (bank 255 (by decide) le_rfl).trans b.zero⟩,
    (fr 211 (by rw [ShortestRAM.mem_unitsWrites]; omega)).trans h.rank,
    (fr 214 (by rw [ShortestRAM.mem_unitsWrites]; omega)).trans h.base,
    (fr 126 (by rw [ShortestRAM.mem_unitsWrites]; omega)).trans h.count⟩

theorem identity_table (h : Edge.TableAt v a (SVPBoost.unit (n := n))) :
    Edge.TableAt v a (1 : Tiny.Change n) := by
  intro i j
  rw [h i j, Matrix.one_apply, SVPBoost.unit]
  simp only [Fin.ext_iff, eq_comm]

/-- Memory execution for any shape. Independence is used later
to charge the entire square against the original wire length. -/
theorem exact_run (h : Entry c A t before u) :
    let L := (cvpBits A t).length
    let a := ColumnRAM.frontier L m n
    ∃ v, Traced (window c L m n) text u v (ticks n) (writes a n) (log a n) ∧
      FlagLayout.Initial c A t v := by
  intro L a
  let W := window c L m n
  have init := header_eval h
  have high : 258 ≤ a := (layout L m n).changeHigh
  have cap : a+n*n ≤ W.hi := le_rfl
  have rank : n+0 ≤ W.hi := by have := Nat.le_mul_self n; omega
  obtain ⟨v, trace, table, _⟩ := ShortestRAM.units_exact high cap rank init.base init.rank init.count
  have full : Traced W text u v (ticks n) (writes a n) (log a n) :=
    ((header_trace h).enlarge Finset.subset_union_left).seq (trace.enlarge Finset.subset_union_right)
  have old := preserve h full.frame
  exact ⟨v, full, layout L m n, (init.keep trace.frame).header, old.original, old.scores,
    old.target, old.columns, old.rhs, identity_table table, old.clean⟩

theorem runs (h : Entry c A t before u) :
    let L := (cvpBits A t).length
    let E := writes (ColumnRAM.frontier L m n) n
    Runs (window c L m n) text u (ticks n) E (FlagLayout.Initial c A t) ∧
      PrefixIn text u (ticks n) E := by
  obtain ⟨v, path, out⟩ := exact_run h
  exact ⟨path.toExactRun.runs out, path.writes⟩

#print axioms preserve
#print axioms saved_tape
#print axioms Installed.keep
#print axioms identity_table
#print axioms exact_run
#print axioms runs

/-! ## A journal of the actual instructions

The indirect log records what is stored. The journal additionally records
direct writes and control transfers, so it can account for elapsed time
at every intermediate state. Both use the existing identity loop.
-/

private theorem record_block {W : Window} {ops : Ops} {E : Finset ℕ}
    (path : Edge.ExactRun W (block ops) u v ops.length E) (safe : safeBlock W ops u) :
    ColumnRAM.Trace W (block ops) u v ops.length E := by
  obtain ⟨len, det, small⟩ := ColumnRAM.Trace.block_log safe
  exact ⟨path, _, len, DenomRAM.Recorded.block_ops ops det rfl, small⟩

private theorem record_writer {W : Window} (high : 258 ≤ a) (cap : a+n*n ≤ W.hi)
    (base : u 214 = (a : ℤ)) (rank : u 211 = (n : ℤ)) (zero : u 126 = 0) :
    ∃ v, ColumnRAM.Trace W ShortestRAM.unitsText u v (ShortestRAM.unitsTicks n)
      (ShortestRAM.unitsWrites a n) := by
  have total : n+0 ≤ W.hi := by have := Nat.le_mul_self n; omega
  obtain ⟨x, setup, start, _⟩ := ShortestRAM.setup_exact high cap total base rank zero
  have safe : safeBlock W ShortestRAM.setupOps u := by
    have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have off : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
    have wn : bits (u 211) ≤ (W.env 0).width := by rw [rank]; exact address_word total
    simp [ShortestRAM.setupOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, one, off, wn]
    omega
  have step (k : ℕ) (y : Memory) (hk : k < n*n) (inv : ShortestRAM.PrefixRows a n (k+1) y) :
      ∃ v, ColumnRAM.Trace W (block ShortestRAM.unitOps) y v 7 (ShortestRAM.unitArea a n) ∧
        ShortestRAM.PrefixRows a n k v := by
    let i : Fin (n*n) := ⟨k,hk⟩
    obtain ⟨v, path, next⟩ := ShortestRAM.unit_step high cap i inv
    have idx : y 122 = (i.rev.val : ℤ) := by simp only [inv.index, i, Fin.rev]
    exact ⟨v, record_block path.toExactRun (ShortestRAM.cell_safe high cap i.rev.isLt idx inv hk),
      next⟩
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have ctrl : ctl ∈ ShortestRAM.unitArea a n := by
    simp [ShortestRAM.unitArea, show ctl = 256 from rfl]
  obtain ⟨v, loop, _⟩ := ColumnRAM.Trace.countdown (r := 121)
    (I := ShortestRAM.PrefixRows a n) room ctrl (by omega) (fun _ _ inv => inv.count)
      (fun _ _ inv => inv.control high) step start
  exact ⟨v, (record_block setup.toExactRun safe).seq (loop.enlarge (ShortestRAM.unit_sub a n))⟩

theorem recorded (h : Entry c A t before u) :
    let L := (cvpBits A t).length
    ∃ v, ColumnRAM.Trace (window c L m n) text u v (ticks n)
      (writes (ColumnRAM.frontier L m n) n) := by
  intro L
  have args := header_eval h
  have head := record_block (header_trace h).toExactRun (header_safe h)
  obtain ⟨v, tail⟩ := record_writer (W := window c L m n) (layout L m n).changeHigh
    le_rfl args.base args.rank args.count
  exact ⟨v, (head.enlarge Finset.subset_union_left).seq (tail.enlarge Finset.subset_union_right)⟩

#print axioms recorded

/-! ## Instruction counts and the physical price -/

/-- Independent columns bound the number of new cells by the old matrix
size. This also rules out a positive rank when the row type is empty. -/
theorem square_le (ind : LinearIndependent ℚ A.col) : n*n ≤ m*n := by
  have rank : n ≤ m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using ind.fintype_card_le_finrank
  exact Nat.mul_le_mul_right n rank

theorem ticks_le (t : Fin m → ℚ) (ind : LinearIndependent ℚ A.col) :
    ticks n ≤ 10*(cvpBits A t).length + 28 := by
  have := square_le ind
  have := Wire.cvpBits_entry_count A t
  rw [ticks_eq]
  omega

/-- One charge per tick, with the local return PC bounding all jump
targets. The price depends on the two constants only through their sizes. -/
def feeAt (c : Schedule) (pc L : ℕ) : ℕ :=
  let b := max (L+9) (DenomRAM.addrLen (pc+37))
  let w := L + ScalarBounds.bits c.q + ScalarBounds.bits c.h
  (1 + 3*b + Nat.pow (w+b+3) 2) * (10*L+28)

/-- Executable time and fuel allowance at the public handoff. -/
def fee (c : Schedule) (L : ℕ) : ℕ := feeAt c 261 L

theorem ticks_le_feeAt (pc : ℕ) (c : Schedule) (t : Fin m → ℚ)
    (ind : LinearIndependent ℚ A.col) : ticks n ≤ feeAt c pc (cvpBits A t).length := by
  refine (ticks_le t ind).trans ?_
  unfold feeAt
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem address_bound (pc : ℕ) (fit : m*n+m ≤ L) (sq : n*n ≤ m*n) :
    addressBits (max (ColumnRAM.frontier L m n + n*n) (pc+37)) ≤
      max (L+9) (DenomRAM.addrLen (pc+37)) := by
  rw [DenomRAM.addrLen_eq]
  rcases le_total (ColumnRAM.frontier L m n + n*n) (pc+37) with h | h
  · rw [max_eq_right h]
    exact le_max_right ..
  · rw [max_eq_left h]
    apply le_trans _ (le_max_left ..)
    apply Nat.size_le.mpr
    rw [pow_add]
    have := ColumnRAM.frontier_le fit
    have : L < 2^L := Nat.lt_two_pow_self
    omega

theorem charge_le (pc : ℕ) (c : Schedule) (t : Fin m → ℚ) (ind : LinearIndependent ℚ A.col) :
    let L := (cvpBits A t).length
    (window c L m n).unit (pc+37) * ticks n ≤ feeAt c pc L := by
  intro L
  let b := addressBits (max (ColumnRAM.frontier L m n + n*n) (pc+37))
  let w := L + ScalarBounds.bits c.q + ScalarBounds.bits c.h
  have addr : b ≤ max (L+9) (DenomRAM.addrLen (pc+37)) :=
    address_bound pc (Wire.cvpBits_entry_count A t) (square_le ind)
  change (1+3*b+(w+b+2+1)^2) * ticks n ≤ _
  unfold feeAt
  apply Nat.mul_le_mul _ (ticks_le t ind)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left addr w) 3) 2)

theorem feeAt_poly (c : Schedule) (pc L : ℕ) :
    feeAt c pc L ≤ 4816 * (SafeStart.scale c (pc+37) L)^3 := by
  let S := SafeStart.scale c (pc+37) L
  let b := max (L+9) (DenomRAM.addrLen (pc+37))
  let w := L + ScalarBounds.bits c.q + ScalarBounds.bits c.h
  have scale : S = w + DenomRAM.addrLen (pc+37) + 1 := rfl
  have small : L ≤ w := by unfold w; omega
  have addr : b ≤ S+8 := by unfold b; omega
  have sq : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have base : 1+3*b ≤ 28*S^2 := by omega
  have word : w+b+3 ≤ 12*S := by omega
  have unit : 1+3*b+(w+b+3)^2 ≤ 172*S^2 :=
    (Nat.add_le_add base (Nat.pow_le_pow_left word 2)).trans_eq (by ring)
  exact (Nat.mul_le_mul unit (show 10*L+28 ≤ 28*S by omega)).trans_eq (by unfold S; ring)

theorem feeAt_rate (c : Schedule) (pc : ℕ) :
    CVP.Parameters.HasRate (fun _ L => feeAt c pc L) 0 := by
  apply CVP.Parameters.HasRate.poly (4816 * (SafeStart.scale c (pc+37) 0)^3) 3
  intro _ L
  have base : SafeStart.scale c (pc+37) L ≤ SafeStart.scale c (pc+37) 0 * (L+1) := by
    unfold SafeStart.scale
    nlinarith
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact (feeAt_poly c pc L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 3))

theorem fee_rate (c : Schedule) : CVP.Parameters.HasRate (fun _ L => fee c L) 0 :=
  feeAt_rate c 261

#print axioms square_le
#print axioms feeAt
#print axioms fee
#print axioms ticks_le
#print axioms ticks_le_feeAt
#print axioms address_bound
#print axioms charge_le
#print axioms feeAt_poly
#print axioms feeAt_rate
#print axioms fee_rate

/-! ## Placement in arbitrary host code -/

/-- The same returned memory witnesses the library trace, the ordered
indirect accesses, the physical run and the projected-loop invariant. -/
structure Placed (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (H : Program) (s z : State) : Prop where
  entry : ∃ before, Entry c A t before s.mem
  start : s.halted = false
  here : At H s.pc (code s.pc)
  trace : Traced (window c (cvpBits A t).length m n) text s.mem z.mem (ticks n)
    (writes (ColumnRAM.frontier (cvpBits A t).length m n) n)
    (log (ColumnRAM.frontier (cvpBits A t).length m n) n)
  span : Span (window c (cvpBits A t).length m n) (s.pc+37) H s z (ticks n)
  pc : z.pc = s.pc + 37
  live : z.halted = false
  result : FlagLayout.Initial c A t z.mem

/-- No position, clock, peak or scratch restriction is required. -/
theorem placed_at (h : Entry c A t before s.mem) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) : ∃ z, Placed c A t H s z := by
  obtain ⟨v, path, out⟩ := exact_run h
  obtain ⟨z, mem, pc, running, host⟩ := path.steps s rfl
  subst v
  exact ⟨z, ⟨before, h⟩, live, here, path, host H live here _ le_rfl, pc, running live, out⟩

namespace Placed

variable (r : Placed c A t H s z)
include r

theorem law : run H (ticks n) s = PMF.pure z := r.span.run

/-- The journal ends at the very same state as the ordered store trace. -/
theorem execution :
    let L := (cvpBits A t).length
    ColumnRAM.Execution (window c L m n) H s z text (ticks n)
      (writes (ColumnRAM.frontier L m n) n) := by
  obtain ⟨_, h⟩ := r.entry
  obtain ⟨_, path⟩ := recorded h
  obtain ⟨x, _, exec⟩ := path.placed r.start r.here
  have same := exec.member
  rw [r.law, PMF.mem_support_pure_iff] at same
  exact same ▸ exec

/-- Cumulative sums use the actual fetched opcodes and operand memories. -/
theorem bill : DenomRAM.Billed H s z (ticks n) := r.execution.bill

theorem well (wf : WellFormed s) : WellFormed z :=
  Input.run_wellFormed wf (show z ∈ (run H (ticks n) s).support by rw [r.law]; simp)

theorem time (ind : LinearIndependent ℚ A.col) :
    z.time ≤ s.time + feeAt c s.pc (cvpBits A t).length :=
  r.span.time.trans (Nat.add_le_add_left (charge_le s.pc c t ind) _)

theorem resume (fuel : ℕ) : run H (ticks n + fuel) s = run H fuel z := by
  rw [run_add, r.law, PMF.pure_bind]

theorem runs :
    let L := (cvpBits A t).length
    Runs (window c L m n) text s.mem (ticks n) (writes (ColumnRAM.frontier L m n) n)
      (fun v => v = z.mem ∧ FlagLayout.Initial c A t v) := by
  intro L
  exact r.trace.toExactRun.runs ⟨rfl, r.result⟩

theorem prefixIn :
    PrefixIn text s.mem (ticks n) (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) :=
  r.trace.writes

theorem frame :
    SameOutside (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) s.mem z.mem :=
  r.trace.frame

theorem writePrefix :
    WritePrefix H s (ticks n) (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) :=
  r.prefixIn H s rfl r.start r.here

theorem frame_at {x : State} (hj : j ≤ ticks n) (hx : x ∈ (run H j s).support) :
    SameOutside (writes (ColumnRAM.frontier (cvpBits A t).length m n) n) s.mem x.mem :=
  r.writePrefix.frame j hj x hx

theorem preserved_at {x : State} (hj : j ≤ ticks n)
    (hx : x ∈ (run H j s).support) : Preserved A t x.mem := by
  obtain ⟨_, h⟩ := r.entry
  exact preserve h (r.frame_at hj hx)

/-- The writer receives the actual return registers from the column cache.
The installed header stays valid during all iterations and the exit test. -/
theorem writer_entry :
    ∃ x, run H 20 s = PMF.pure x ∧ x.pc = s.pc+20 ∧ x.halted = false ∧
      At H x.pc (fragment ctl (lowered ShortestRAM.unitsText) x.pc) ∧
      SameOutside headerWrites s.mem x.mem ∧ Installed c A t x.mem ∧
      x.mem 211 = s.mem 200 ∧ x.mem 214 = s.mem 217 ∧ x.mem 126 = 0 ∧
      run H (ShortestRAM.unitsTicks n) x = PMF.pure z ∧
      ∀ i ≤ ShortestRAM.unitsTicks n, ∀ y ∈ (run H i x).support, Installed c A t y.mem := by
  obtain ⟨_, h⟩ := r.entry
  have here : At H s.pc (fragment ctl
    (lowered (.seq (block headerOps) ShortestRAM.unitsText)) s.pc) := r.here
  have head := header_trace h
  obtain ⟨x, mem, pc, running, host⟩ := head.steps s rfl
  have first := (host H r.start here.first _ le_rfl).run
  have loc : At H x.pc (fragment ctl (lowered ShortestRAM.unitsText) x.pc) := pc ▸ here.second
  have args : Installed c A t x.mem := mem.symm ▸ header_eval h
  have last := r.law
  rw [ticks, run_add, first, PMF.pure_bind] at last
  refine ⟨x, first, pc, running r.start, loc, mem.symm ▸ head.frame, args,
    args.rank.trans h.protectedInput.input.rank.symm, args.base.trans h.pointers.next.symm,
    args.count, last, ?_⟩
  let L := (cvpBits A t).length
  obtain ⟨_, tail⟩ := record_writer (W := window c L m n) (layout L m n).changeHigh
    le_rfl args.base args.rank args.count
  intro i hi y hy
  exact args.keep ((tail.writes H x rfl (running r.start) loc).frame i hi y hy)

theorem follows :
    Chunks.Follows H s (log (ColumnRAM.frontier (cvpBits A t).length m n) n) :=
  r.trace.accesses H s rfl r.start r.here

/-- One actual indirect store per cell, including every off-diagonal zero. -/
theorem stores :
    let a := ColumnRAM.frontier (cvpBits A t).length m n
    ∃ l : Edge.Log, l.length = ticks n ∧ Chunks.Follows H s l ∧
      ScoreRAM.stores l = List.ofFn (fun i : Fin (n*n) =>
        (a+i.val, (1 : Tiny.Change n) i.divNat i.modNat)) := by
  intro a
  refine ⟨log a n, r.trace.length, r.follows, ?_⟩
  rw [stores_exact]
  apply congrArg List.ofFn
  funext i
  have step := ShortestRAM.indicator_cell i.divNat i.modNat
  rw [Edge.flat_index] at step
  rw [step, SVPBoost.unit, Matrix.one_apply]
  simp only [Fin.ext_iff, eq_comm]

end Placed

/-- Public handoff at PC 261. The host may contain arbitrary code on
either side. Execution returns live at the first instruction after this
fragment, with the entire header and the physical identity in memory. -/
theorem placed (hL : L = (cvpBits A t).length)
    (h : ColumnRAM.Result c A t before (free L m n) (free L m n + (m*n+m)) s.mem)
    (ind : LinearIndependent ℚ A.col) (pc : s.pc = 261)
    (live : s.halted = false) (wf : WellFormed s) (here : At H 261 (code 261)) :
    ∃ z k, run H k s = PMF.pure z ∧ z.pc = 261+(code 261).length ∧
      z.halted = false ∧ WellFormed z ∧ FlagLayout.Initial c A t z.mem ∧
      k ≤ fee c L ∧ z.time ≤ s.time+fee c L := by
  subst L
  obtain ⟨z, r⟩ := placed_at (H := H) h live (by rw [pc]; exact here)
  exact ⟨z, ticks n, r.law, by rw [r.pc, pc, code_length], r.live, r.well wf, r.result,
    ticks_le_feeAt 261 c t ind, by simpa only [pc, fee] using r.time ind⟩

#print axioms placed_at
#print axioms Placed.law
#print axioms Placed.execution
#print axioms Placed.bill
#print axioms Placed.well
#print axioms Placed.runs
#print axioms Placed.prefixIn
#print axioms Placed.frame
#print axioms Placed.writePrefix
#print axioms Placed.frame_at
#print axioms Placed.preserved_at
#print axioms Placed.writer_entry
#print axioms Placed.follows
#print axioms Placed.stores
#print axioms Placed.time
#print axioms Placed.resume
#print axioms placed

/-! ## Link to the public bit input -/

open LinftySVP.Algorithm (execute)

/-- The complete deterministic prefix. The caller appends its loop at 298. -/
def fixed (c : Schedule) : Program := ColumnRAM.fixed c ++ code 261

theorem fixed_length (c : Schedule) : (fixed c).length = 298 := by
  rw [fixed, List.length_append, ColumnRAM.fixed_length, code_length]

theorem deterministic (pc : ℕ) : (code pc).all Pilot.Relay.oldClean = true := rfl

theorem fixed_deterministic (c : Schedule) : (fixed c).all Pilot.Relay.oldClean = true := by
  rw [fixed, List.all_append, ColumnRAM.fixed_deterministic, deterministic]
  rfl

def totalTicks (c : Schedule) (m n L : ℕ) : ℕ := ColumnRAM.totalTicks c m n L + ticks n

def budget (c : Schedule) (L : ℕ) : ℕ := ColumnRAM.budget c L + fee c L

theorem budget_rate (c : Schedule) : CVP.Parameters.HasRate (fun _ L => budget c L) 0 :=
  (ColumnRAM.budget_rate c).add (fee_rate c)

/-- End-to-end composition with any suffix. Only the earlier positive-rank
test in SafeStart needs the lower bound on the schedule parameter. -/
theorem fixed_run (rest : Program) (A : Basis m n) (t : Fin m → ℚ)
    (ind : LinearIndependent ℚ A.col) (schedule : 0 < n → 100000 ≤ c.q) :
    let H := fixed c ++ rest
    let xs := cvpBits A t
    let k := totalTicks c m n xs.length
    ∃ s z, execute H xs (ColumnRAM.totalTicks c m n xs.length) = PMF.pure s ∧
      s.pc = 261 ∧ Placed c A t H s z ∧ execute H xs k = PMF.pure z ∧
      z.pc = 298 ∧ z.halted = false ∧ WellFormed z ∧ At H z.pc rest ∧
      FlagLayout.Initial c A t z.mem ∧ CVPBase.RAM.Relocate.Saved xs z.mem ∧
      k ≤ 74*xs.length+181 ∧ z.time ≤ budget c xs.length ∧
      ∀ fuel, execute H xs (k+fuel) = run H fuel z := by
  rw [fixed, List.append_assoc]
  intro H xs k
  obtain ⟨_, s, front, _, _, first, pc, live, loc, bound, time, well, _, resume⟩ :=
    ColumnRAM.fixed_run (c := c) (code 261 ++ rest) A t schedule
  have here : At H s.pc (code s.pc) := by rw [pc] at loc ⊢; exact loc.left
  obtain ⟨z, r⟩ := placed_at front.result live here
  have law : execute H xs k = PMF.pure z := (resume _).trans r.law
  have tail := loc.right
  rw [pc, code_length] at tail
  have exit : z.pc = 298 := by rw [r.pc, pc]
  have paid := r.time ind
  rw [pc] at paid
  exact ⟨s, z, first, pc, r, law, exit, r.live, r.well well, by rw [exit]; exact tail, r.result,
    saved_tape ind r.frame (front.saved (SafeStart.shape_of_independent ind)),
    (Nat.add_le_add bound (ticks_le t ind)).trans (by dsimp only [xs]; omega),
    paid.trans (Nat.add_le_add_right time _), Input.continue_run law⟩

#print axioms fixed
#print axioms fixed_length
#print axioms deterministic
#print axioms fixed_deterministic
#print axioms totalTicks
#print axioms budget
#print axioms budget_rate
#print axioms fixed_run

namespace Boundary

/-- No store and no high scratch write at rank zero, even with nonempty
target arrays. The writer still runs its setup and failed loop test. -/
theorem zero_rank {A : Basis m 0} (h : Entry c A t before s.mem)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ z, Placed c A t H s z ∧ run H 28 s = PMF.pure z ∧
      z.mem 245 = z.mem 246 ∧ z.mem 247 = 0 ∧ z.mem 248 = 0 ∧
      (∀ j ≤ 28, ∀ x ∈ (run H j s).support, ∀ i ≥ 257, x.mem i = s.mem i) ∧
      Chunks.Follows H s (List.replicate 28 none) := by
  obtain ⟨z, r⟩ := placed_at h live here
  have b := r.result.header
  refine ⟨z, r, r.law, b.change.trans b.next.symm, b.index, b.left, ?_, r.follows⟩
  intro j hj x hx i hi
  have fr := r.frame_at hj hx
  exact fr i (by rw [mem_writes]; omega)

/-- The four-bit wire, both dimensions zero. The three data pointers
coincide and the relocated tape begins immediately after scratch 126. -/
theorem empty (c : Schedule) (A : Basis 0 0) (t : Fin 0 → ℚ) (rest : Program) :
    let H := fixed c ++ rest
    ∃ z, execute H (cvpBits A t) 195 = PMF.pure z ∧ z.pc = 298 ∧ z.halted = false ∧
      WellFormed z ∧ At H z.pc rest ∧ FlagLayout.Initial c A t z.mem ∧
      CVPBase.RAM.Relocate.Saved (cvpBits A t) z.mem ∧
      z.mem 244 = 392 ∧ z.mem 245 = 392 ∧ z.mem 246 = 392 ∧ Guest.Clean 392 z.mem := by
  obtain ⟨_, z, _, _, _, law, pc, live, wf, tail, out, tape, _⟩ :=
    fixed_run (c := c) rest A t linearIndependent_empty_type (by omega)
  have len : (cvpBits A t).length = 4 := Wire.cvpBits_zero_rows_length A t
  have steps : totalTicks c 0 0 (cvpBits A t).length = 195 := by
    rw [len, totalTicks, ColumnRAM.totalTicks, SafeStart.fixedTicks, SafeStart.total,
      (Branch.test_zero c).2.2]
    rfl
  rw [steps] at law
  have bank := out.header
  have clean := out.clean
  rw [len] at bank clean
  exact ⟨z, law, pc, live, wf, tail, out, tape, bank.cols, bank.change, bank.next, clean⟩

/-- Both off-diagonal zeros are stored, even on an already zero tail. -/
theorem rank_two {A : Basis m 2} (h : Entry c A t before s.mem)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let a := ColumnRAM.frontier (cvpBits A t).length m 2
    ∃ z, Placed c A t H s z ∧ run H 68 s = PMF.pure z ∧
      z.mem a = 1 ∧ z.mem (a+1) = 0 ∧ z.mem (a+2) = 0 ∧ z.mem (a+3) = 1 ∧
      Guest.Clean (a+4) z.mem ∧ ∃ l : Edge.Log, l.length = 68 ∧ Chunks.Follows H s l ∧
        stores l = [(a,1), (a+1,0), (a+2,0), (a+3,1)] := by
  intro a
  obtain ⟨z, r⟩ := placed_at h live here
  have cells : Edge.TableAt z.mem a (1 : Tiny.Change 2) := r.result.coeff
  refine ⟨z, r, r.law, cells 0 0, cells 0 1, cells 1 0, cells 1 1, r.result.clean,
    log a 2, r.trace.length, r.follows, ?_⟩
  rw [stores_exact]
  rfl

#print axioms zero_rank
#print axioms empty
#print axioms rank_two

end Boundary

end CVPRelease.FlagStart
