import ExactCVP.ReleaseChunksIndex

/-! Fixed programs for a block and its loop bound. All sizes, addresses and
the block number are runtime inputs. There is no preinitialised scratch. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Registers 200 through 204 hold source, destination, length, block size
and zero-based block number. All five survive the copy. -/
structure Args (m : Memory) (src dst N T b : ℕ) : Prop where
  source : m 200 = (src : ℤ)
  target : m 201 = (dst : ℤ)
  length : m 202 = (N : ℤ)
  size : m 203 = (T : ℤ)
  index : m 204 = (b : ℤ)

/-- The copy owns just six direct registers, compiler control, and the output. -/
def copyWrites (dst T : ℕ) : Finset ℕ := rg 20 6 ∪ {256} ∪ rg dst T

theorem mem_copyWrites {a dst T : ℕ} :
    a ∈ copyWrites dst T ↔ (20 ≤ a ∧ a < 26 ∨ a = 256) ∨ dst ≤ a ∧ a < dst + T := by
  simp only [copyWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

/-- Jump straight to the requested block. Register 20 holds one, 21 the
countdown, 22 the clamped offset and 23 the next destination address. -/
def initOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨22, by decide⟩ ⟨204, by decide⟩ ⟨203, by decide⟩,
   .mul ⟨21, by decide⟩ ⟨203, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨23, by decide⟩ ⟨201, by decide⟩ ⟨20, by decide⟩]

/-- The only indirect accesses in one round. Register 24 holds the source
address and register 25 holds the unmodified payload. -/
def fetchOps : Ops :=
  [.add ⟨24, by decide⟩ ⟨200, by decide⟩ ⟨22, by decide⟩,
   .load ⟨25, by decide⟩ ⟨24, by decide⟩,
   .store ⟨23, by decide⟩ ⟨25, by decide⟩]

/-- Carry at the end of the source cancels the increment, for every
subsequent iteration as well. No padded source address is dereferenced. -/
def advanceOps : Ops :=
  [.add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨24, by decide⟩ ⟨22, by decide⟩ ⟨202, by decide⟩,
   .sub ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨24, by decide⟩,
   .add ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨20, by decide⟩,
   .sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩]

def copyBody : Text := .seq (block fetchOps) (block advanceOps)

/-- Fixed deterministic text, including the counted loop. -/
def copyText : Text := .seq (block initOps) (.whilePos ⟨21, by decide⟩ copyBody)

theorem copyText_clean : coinFree (lowered copyText) = true := rfl

theorem copyText_size : (lowered copyText).size = 17 := rfl

/-- Four instructions before the loop, eight per body, three per successful
test and back edge, and three to leave the loop. -/
def copyTicks (T : ℕ) := 4 + (T * (8 + 3) + 3)

theorem copyTicks_rate (T : ℕ) : copyTicks T = 11 * T + 7 ∧ copyTicks T ≤ 11 * (T + 1) := by
  unfold copyTicks
  omega

/-- Compute a reusable count in 205. The copy never writes that register. -/
def countOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .sub ⟨205, by decide⟩ ⟨202, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨205, by decide⟩ ⟨205, by decide⟩ ⟨203, by decide⟩,
   .add ⟨205, by decide⟩ ⟨205, by decide⟩ ⟨20, by decide⟩]

def countText : Text := block countOps

theorem countText_clean : coinFree (lowered countText) = true := rfl

theorem countText_size : (lowered countText).size = 4 := rfl

/-- The exact-length evidence from which we package a bounded `Runs` result. -/
structure Exact (w : Window) (t : Text) (m u : Memory) (k : ℕ) (E : Finset ℕ) : Prop where
  steps : Steps w t m u k
  frame : SameOutside E m u
  writes : PrefixIn t m k E

namespace Exact

theorem runs {w : Window} {t : Text} {m u : Memory} {k : ℕ} {E : Finset ℕ}
    {post : Memory → Prop} (path : Exact w t m u k E) (value : post u) :
    Runs w t m k E post :=
  ⟨u, k, path.steps, le_rfl, value, path.frame, path.writes⟩

theorem ofBlock {w : Window} {m : Memory} {E : Finset ℕ} (ops : Ops)
    (safe : safeBlock w ops m) (writes : writesIn E ops m) :
    Exact w (block ops) m (evalBlock ops m) ops.length E :=
  ⟨Steps.block _ safe, evalBlock_frame writes, prefixIn_block _ safe writes⟩

theorem seq {w : Window} {t s : Text} {m u v : Memory} {k l : ℕ} {E : Finset ℕ}
    (p : Exact w t m u k E) (q : Exact w s u v l E) :
    Exact w (.seq t s) m v (k + l) E := by
  refine ⟨p.steps.seq q.steps, p.frame.trans q.frame, ?_⟩
  simpa only [Finset.union_self] using prefixIn_seq p.steps p.writes q.writes

end Exact

variable {w : Window} {m : Memory} {N T : ℕ}

/-- The count fits in the original length's bit width, even if `T > N`. -/
theorem count_bits (hN : 0 < N) (hT : 0 < T) :
    bits (blocks N T : ℤ) ≤ addressBits N :=
  Nat.size_le_size (block_count_bounds hN hT).2

/-- Exact input and output registers for the count, with no array placement
assumptions. The intermediate dividend and quotient fit the length width. -/
theorem count_exact (hN : 0 < N) (hT : 0 < T) (room : 205 < w.hi)
    (wn : addressBits N ≤ (w.env 0).width) (wt : addressBits T ≤ (w.env 0).width)
    (hn : m 202 = (N : ℤ)) (ht : m 203 = (T : ℤ)) :
    Exact w countText m ((m.update 20 1).update 205 (blocks N T : ℤ)) 4 {20, 205} := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have sub : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) := by omega
  have wsub : addressBits (N - 1) ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.sub_le N 1)).trans wn
  have wdiv : addressBits ((N - 1) / T) ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.div_le_self _ _)).trans wsub
  have safe : safeBlock w countOps m := by
    simp [countOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, hn, ht, sub, ← Int.natCast_ediv,
      one, wn, wt, wsub, wdiv]
    omega
  have writes : writesIn {20, 205} countOps m := by
    simp [countOps, writesIn, Named.Op.lower, Op.writeAddress]
  have out : evalBlock countOps m = (m.update 20 1).update 205 (blocks N T : ℤ) := by
    simp [countOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hn, ht,
      sub, blocks_eq_succ hN hT, Int.natCast_ediv, Finsupp.update_idem]
  rw [← out]
  exact Exact.ofBlock countOps safe writes

/-- Scalar interface for a caller setting up loop bounds. -/
theorem count_run (hN : 0 < N) (hT : 0 < T) (room : 205 < w.hi)
    (wn : addressBits N ≤ (w.env 0).width) (wt : addressBits T ≤ (w.env 0).width)
    (hn : m 202 = (N : ℤ)) (ht : m 203 = (T : ℤ)) :
    Runs w countText m 4 {20, 205} (fun u =>
      u 202 = (N : ℤ) ∧ u 203 = (T : ℤ) ∧ u 20 = 1 ∧ u 205 = (blocks N T : ℤ) ∧
      0 < u 205 ∧ bits (u 205) ≤ addressBits N ∧ bits (u 205) ≤ (w.env 0).width) := by
  apply (count_exact hN hT room wn wt hn ht).runs
  have pos := (block_count_bounds hN hT).1
  have wide : addressBits (blocks N T) ≤ addressBits N := count_bits hN hT
  simp [Finsupp.update_apply, hn, ht, pos, wide, wide.trans wn]

end CVPRelease.Chunks
