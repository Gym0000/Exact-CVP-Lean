import ExactCVP.ReleaseVerifyBlockPrepare

/-! # Loading the three encoded words and checking their unshifted sum -/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (blockLog indirect)

variable {N base v : ℕ} {W : Window} {x : Block N} {m s : Memory} {p : Coord N}

/-- Each event contains both the effective address and the word loaded. -/
def reads (base : ℕ) (x : Block N) (p : Coord N) : Edge.Log :=
  [some (.read (abAddr base p) (x.ab p.1 p.2.1)),
   some (.read (bcAddr base p) (x.bc p.2.1 p.2.2)),
   some (.read (caAddr base p) (x.ca p.2.2 p.1))]

structure Loaded (m : Memory) (x : Block N) (p : Coord N) : Prop where
  ab : m 23 = (x.ab p.1 p.2.1 : ℤ)
  bc : m 24 = (x.bc p.2.1 p.2.2 : ℤ)
  ca : m 25 = (x.ca p.2.2 p.1 : ℤ)

/-- The addresses are in registers on entry. Frame through preparation and
the two earlier loads to read the original values at all three addresses. -/
theorem load_checked (room : Room W base N) (free : Separate base p)
    (encoded : BlockABI.Encoded s base x) (width : Widths W x p v)
    (fr : SameOutside early s m) (addr : Addresses m base p) :
    ∃ u, Checked W (block loadOps) m u (rg 20 6) (reads base x p) ∧ Loaded u x p := by
  have top := room.ctrl
  obtain ⟨a,b,c⟩ := room.bounds p
  have wa : addressBits (abAddr base p) ≤ (W.env 0).width := address_word a.le
  have wb : addressBits (bcAddr base p) ≤ (W.env 0).width := address_word b.le
  have wc : addressBits (caAddr base p) ≤ (W.env 0).width := address_word c.le
  have xa : addressBits (x.ab p.1 p.2.1) ≤ (W.env 0).width :=
    data_word (z := (x.ab p.1 p.2.1 : ℤ)) width.ab
  have xb : addressBits (x.bc p.2.1 p.2.2) ≤ (W.env 0).width :=
    data_word (z := (x.bc p.2.1 p.2.2 : ℤ)) width.bc
  have xc : addressBits (x.ca p.2.2 p.1) ≤ (W.env 0).width :=
    data_word (z := (x.ca p.2.2 p.1 : ℤ)) width.ca
  obtain ⟨ea,eb,ec⟩ := read_encoded encoded p
  have ra := (fr _ free.ab).trans ea
  have rb := (fr _ free.bc).trans eb
  have rc := (fr _ free.ca).trans ec
  have b23 : bcAddr base p ≠ 23 := by have h := free.bc; rw [mem_early] at h; omega
  have c23 : caAddr base p ≠ 23 := by have h := free.ca; rw [mem_early] at h; omega
  have c24 : caAddr base p ≠ 24 := by have h := free.ca; rw [mem_early] at h; omega
  refine ⟨_, Checked.ops loadOps ?_ ?_ (by simp [loadOps, Named.Op.lower]) ?_ rfl, ?_⟩
  · simp [loadOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, addr.ab, addr.bc, addr.ca, b23, c23, c24,
      ra, rb, rc, a, b, c, wa, wb, wc, xa, xb, xc]
    omega
  · simp [loadOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [loadOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect, reads,
      Finsupp.update_apply, addr.ab, addr.bc, addr.ca, b23, c23, c24, ra, rb, rc]
  · constructor <;> simp [loadOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, addr.ab, addr.bc, addr.ca, b23, c23, c24, ra, rb, rc]

theorem sum_checked (room : Room W base N) (width : Widths W x p v) (data : Loaded m x p) :
    ∃ u, Checked W (block sumOps) m u (rg 20 6) [none, none] ∧
      u 23 = (value x 0 p : ℤ) := by
  have top := room.ctrl
  have large := width_room room
  have wa : addressBits (x.ab p.1 p.2.1) ≤ W.width := width.ab
  have wb : addressBits (x.bc p.2.1 p.2.2) ≤ W.width := width.bc
  have wc : addressBits (x.ca p.2.2 p.1) ≤ W.width := width.ca
  have partialSum := width.total.1
  refine ⟨_, Checked.ops sumOps ?_ ?_ (by simp [sumOps, Named.Op.lower]) rfl rfl, ?_⟩
  · simp [sumOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, data.ab, data.bc, data.ca]
    omega
  · simp [sumOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [sumOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      data.ab, data.bc, data.ca, sum_eq]

theorem quotient_width {a : ℕ} (b : ℕ) (width : bits ((a : ℤ) + 1) ≤ (W.env 0).width) :
    bits (((a : ℤ)+1) / ((b : ℤ)+1)) ≤ (W.env 0).width := by
  rw [← Int.natCast_succ, ← Int.natCast_succ, ← Int.natCast_ediv]
  rw [← Int.natCast_succ] at width
  exact (Nat.size_le_size (Nat.div_le_self _ _)).trans width

/-- The comparison has fixed cost for equality and for both orders of failure.
It changes no coordinate word. -/
theorem compare_checked {a : ℕ} (room : Room W base N)
    (total : m 23 = (a : ℤ)) (word : m 245 = (v : ℤ))
    (hw : bits (a : ℤ) ≤ W.width + 2) (hv : v.size ≤ W.width) :
    ∃ u, Checked W (block compareOps) m u (insert 250 (rg 20 6)) (List.replicate 6 none) ∧
      u 250 = if a = v then 1 else 0 := by
  have top := room.ctrl
  have large := width_room room
  have ha : addressBits a ≤ (W.env 0).width := hw.trans (by omega)
  have hb : addressBits v ≤ (W.env 0).width := data_word (z := (v : ℤ)) hv
  have small : bits (1 : ℤ) ≤ W.width+2 := by change 1 ≤ _; omega
  have one : bits (1 : ℤ) ≤ (W.env 0).width := small.trans (by omega)
  have ia := (bits_add_bound _ _ hw small).trans large
  have vb : bits (v : ℤ) ≤ W.width+2 := hv.trans (by omega)
  have ib := (bits_add_bound _ _ vb small).trans large
  have qa := quotient_width v ia
  have qb := quotient_width a ib
  refine ⟨_, Checked.ops compareOps ?_ ?_ (by simp [compareOps, Named.Op.lower]) rfl rfl, ?_⟩
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, total, word, ha, hb, one, ia, ib, qa, qb]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      total, word, quotient_test]

theorem finish_checked (room : Room W base N) (width : Widths W x p v) (data : Loaded m x p)
    (digits : Digits m p) (word : m 245 = (v : ℤ)) :
    ∃ u, Checked W finish m u writes (List.replicate 8 none) ∧
      Digits u p ∧ u 250 = if value x 0 p = v then 1 else 0 := by
  obtain ⟨a, sum, total⟩ := sum_checked room width data
  obtain ⟨b, cmp, tag⟩ := compare_checked room total
    ((sum.path.frame 245 (by simp)).trans word) width.total.2 width.cand
  have path := (sum.mono (Finset.subset_insert 250 _)).seq cmp
  have sub : insert 250 (rg 20 6) ⊆ writes := by
    intro i hi
    simp only [Finset.mem_insert, mem_rg] at hi
    rw [mem_writes]
    omega
  have fr := path.path.frame
  exact ⟨b, path.mono sub, ⟨(fr 251 (by simp)).trans digits.i,
    (fr 252 (by simp)).trans digits.j, (fr 253 (by simp)).trans digits.k⟩, tag⟩

def candidateLog (base : ℕ) (x : Block N) (p : Coord N) : Edge.Log :=
  List.replicate 17 none ++ (reads base x p ++ List.replicate 8 none)

/-- This arm returns the digits even on a mismatch. Only an exact match
enables the output, as required by the ABI. -/
theorem candidate_checked (hN : 0 < N) (room : Room W base N)
    (free : Separate base (decode hN v)) (width : Widths W x (decode hN v) v)
    (dim : m 210 = (N : ℤ)) (ptr : m 212 = (base : ℤ))
    (encoded : BlockABI.Encoded m base x) (word : m 245 = (v : ℤ)) :
    ∃ u, Checked W candidate m u writes (candidateLog base x (decode hN v)) ∧
      BlockABI.Result u (verify hN x (some v)) ∧ Digits u (decode hN v) := by
  obtain ⟨a, prep, digits, addr⟩ := prepare_checked hN room dim ptr word width.cand
  obtain ⟨b, load, data⟩ := load_checked room free encoded width prep.path.frame addr
  have val := (load.path.frame 245 (by simp)).trans
    ((prep.path.frame 245 (by simp [mem_early])).trans word)
  obtain ⟨c, last, d, flag⟩ := finish_checked room width data (digits.keep load.path.frame) val
  have sub : rg 20 6 ⊆ writes := Finset.subset_union_left.trans early_subset
  refine ⟨c, (prep.mono early_subset).seq ((load.mono sub).seq last), ?_, d⟩
  by_cases matchVal : value x 0 (decode hN v) = v
  · simp only [verify, Option.bind_some, matchVal, ↓reduceIte] at flag ⊢
    exact ⟨flag, d.i, d.j, d.k⟩
  · simp only [verify, Option.bind_some, matchVal, ↓reduceIte] at flag ⊢
    exact flag

#print axioms reads
#print axioms load_checked
#print axioms compare_checked
#print axioms candidate_checked

end CVPRelease.VerifyBlock
