import ExactCVP.ReleaseTicketRound

/-! Execute the comparison, move one endpoint and recompute the gap. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

variable {N base t lo hi : ℕ} {w : Window} {m : Memory} {p : Fin N → ℕ} {i : Fin N}

/-- Equality belongs to the right branch. -/
def nextLo (p : Fin N → ℕ) (t lo : ℕ) (i : Fin N) := if t < p i then lo else i.val + 1
def nextHi (p : Fin N → ℕ) (t hi : ℕ) (i : Fin N) := if t < p i then i.val else hi

/-- Includes the comparison jump, the endpoint write and the gap update.
The fall-through branch also executes a two-instruction transfer. -/
def branchTicks (p : Fin N → ℕ) (t : ℕ) (i : Fin N) := if t < p i then 3 else 5

theorem Bounds.diff_word (b : Bounds w base p t) (i : Fin N) :
    bits ((p i : ℤ) - (t : ℤ)) ≤ (w.env 0).width := by
  apply data_word
  have a : p i < 2^w.width := Nat.size_le.mp (b.cells i)
  have d : t < 2^w.width := Nat.size_le.mp b.ticket
  apply Nat.size_le.mpr
  omega

private theorem refresh_path (b : Bounds w base p t) (ord : lo ≤ hi) (endOK : hi ≤ N)
    (lower : m 20 = (lo : ℤ)) (upper : m 21 = (hi : ℤ))
    (two : m 23 = 2) (one : m 24 = 1) :
    ∃ v, Path w writes (block refresh) m v 1 [] ∧ Cursor v lo hi := by
  have room := b.room
  have fits := b.fits
  have low : addressBits lo ≤ (w.env 0).width := address_word (i := lo) (by omega)
  have high : addressBits hi ≤ (w.env 0).width := address_word (i := hi) (by omega)
  have safe : safeBlock w refresh m := by
    simp [refresh, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, lower, upper]
    omega
  have written : writesIn writes refresh m := by
    simp [refresh, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Path.block refresh safe written, ?_⟩
  constructor <;> simp [refresh, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    lower, upper, two, one, Nat.cast_sub ord]

theorem branch_path (b : Bounds w base p t) (c : Probed m lo hi i p t)
    (active : lo < hi) (endOK : hi ≤ N) (hm : mid lo hi = i.val) :
    ∃ v, Path w writes (.seq chooseHalf (block refresh)) m v (branchTicks p t i) [] ∧
      Cursor v (nextLo p t lo i) (nextHi p t hi i) := by
  have room := b.room
  have fits := b.fits
  have bounds := mid_bounds active
  have word : bits (m 27) ≤ (w.env 0).width := c.diff ▸ b.diff_word i
  by_cases yes : t < p i
  · simp only [branchTicks, nextLo, nextHi, ite_eq_left yes]
    have low : addressBits lo ≤ (w.env 0).width := address_word (i := lo) (by omega)
    have half : bits (((hi-lo)/2 : ℕ) : ℤ) ≤ (w.env 0).width :=
      address_word (i := (hi-lo)/2) (by omega)
    simp only [Int.natCast_ediv, Nat.cast_ofNat] at half
    have safe : safeBlock w leftOps m := by
      simp [leftOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
        memoryAddresses, operands, c.lower, c.half]
      omega
    have written : writesIn writes leftOps m := by
      simp [leftOps, writesIn, Named.Op.lower, Op.writeAddress]
    have on : 0 < m 27 := by rw [c.diff]; omega
    have path : Path w writes chooseHalf m (evalBlock leftOps m) 2 [] :=
      Path.positive (r := r[27]) on room word (Path.block leftOps safe written)
    have center : (lo : ℤ) + (((hi-lo)/2 : ℕ) : ℤ) = (i.val : ℤ) := by
      unfold mid at hm
      omega
    simp only [Int.natCast_ediv, Nat.cast_ofNat] at center
    obtain ⟨v, last, state⟩ := refresh_path (m := evalBlock leftOps m) (lo := lo)
      (hi := i.val) b (by omega) (by omega)
      (by simp [leftOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.lower])
      (by simp [leftOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        c.lower, c.half, center])
      (by simp [leftOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.two])
      (by simp [leftOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.one])
    exact ⟨v, path.seq last, state⟩
  · simp only [branchTicks, nextLo, nextHi, ite_eq_right yes]
    have middle : addressBits i.val ≤ (w.env 0).width := address_word (i := i.val) (by omega)
    have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
    have safe : safeBlock w rightOps m := by
      simp [rightOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
        memoryAddresses, operands, c.middle, c.one]
      omega
    have written : writesIn writes rightOps m := by
      simp [rightOps, writesIn, Named.Op.lower, Op.writeAddress]
    have off : ¬ 0 < m 27 := by rw [c.diff]; omega
    let u := (evalBlock rightOps m).update 256 1
    have path : Path w writes chooseHalf m u 4 [] :=
      Path.negative (r := r[27]) off room ctrl_mem word (Path.block rightOps safe written)
    obtain ⟨v, last, state⟩ := refresh_path (m := u) (lo := i.val+1) (hi := hi)
      b (by omega) endOK
      (by simp [u, rightOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        c.middle, c.one])
      (by simp [u, rightOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.upper])
      (by simp [u, rightOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.two])
      (by simp [u, rightOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.one])
    exact ⟨v, path.seq last, state⟩

theorem body_path (b : Bounds w base p t) (e : Entry m base p t) (c : Cursor m lo hi)
    (active : lo < hi) (endOK : hi ≤ N) (hm : mid lo hi = i.val) :
    ∃ v, Path w writes body m v (5 + branchTicks p t i) [(base+i.val, (p i : ℤ))] ∧
      Cursor v (nextLo p t lo i) (nextHi p t hi i) := by
  obtain ⟨_, first, d⟩ := probe_path b e c active endOK hm
  obtain ⟨v, last, state⟩ := branch_path b d active endOK hm
  exact ⟨v, first.seq last, state⟩

end CVPRelease.Ticket
