import ExactCVP.ReleaseRouteTapeDigits

/-! # A single tagged record at an arbitrary address -/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem

variable {W : Window} {m v : Mem} {q p B k a : ℕ} {R : Finset ℕ} {α : Type}

structure Shape (m : Mem) (B p k : ℕ) : Prop where
  mark : m 201 = (B : ℤ)
  width : m 202 = (p : ℤ)
  depth : m 203 = (k : ℤ)

structure RecordArgs (m : Mem) (q B p k : ℕ) : Prop extends Shape m B p k where
  stop : m 20 = (↑(q+recordBits B p k : ℕ) : ℤ)

/-- Register 20 now points at the beginning of the skipped mark. -/
structure RecordResult (v : Mem) (q a : ℕ) : Prop where
  start : v 20 = (q : ℤ)
  word : v 21 = (a : ℤ)
  done : v 25 = 0
  one : v 26 = 1

theorem record_frame (fr : SameOutside recordWrites m v) (x : ℕ) (hx : 256 < x) :
    v x = m x := fr x (by simp only [recordWrites, Finset.mem_insert, mem_rg]; omega)

theorem seed_exact (lo : 256 < q) (hi : q+recordBits B p k ≤ W.hi)
    (args : RecordArgs m q B p k) :
    ∃ v, Checked W (block seedOps) m v 3 recordWrites R ∧
      DigitCursor v (q+recordBits B p k) 0 (k+1) ∧ v 26 = 1 := by
  have depth := record_depth B p k
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w₀ : wordBits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wk : addrBits k ≤ (W.env 0).width := address_word (by omega)
  have safe : safeBlock W seedOps m := by
    simp [seedOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      memoryAddresses, operands, Finsupp.update_apply, args.depth, wk, w₀, w₁]
    omega
  have wr : writesIn recordWrites seedOps m := by
    simp [seedOps, writesIn, Named.Op.lower, opWrite, recordWrites]
  have rd : readsIn (allowed R) seedOps m := by
    simp [seedOps, readsIn, Reads, sources, Named.Op.lower, opInstr, mem_allowed]
  refine ⟨_, Checked.ops _ safe wr rd, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [seedOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    args.depth, args.stop]

theorem skip_exact (lo : 256 < q) (hi : q+B ≤ W.hi)
    (mark : m 201 = (B : ℤ)) (one : m 26 = 1) (c : DigitCursor m (q+B) a 0) :
    ∃ v, Checked W (block skipOps) m v 1 recordWrites R ∧ RecordResult v q a := by
  have wq : wordBits ((q : ℤ)+B) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word hi
  have wb : addrBits B ≤ (W.env 0).width := address_word (by omega)
  have safe : safeBlock W skipOps m := by
    simp [skipOps, safeBlock, safeOp, Named.Op.lower, opInstr,
      memoryAddresses, operands, c.ptr, mark, wq, wb]
    omega
  have wr : writesIn recordWrites skipOps m := by
    simp [skipOps, writesIn, Named.Op.lower, opWrite, recordWrites]
  have rd : readsIn (allowed R) skipOps m := by
    simp [skipOps, readsIn, Reads, sources, Named.Op.lower, opInstr, mem_allowed]
  refine ⟨_, Checked.ops _ safe wr rd, ?_⟩
  constructor <;> simp [skipOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    c.ptr, c.acc, c.count, mark, one]

/-- Exact execution for an arbitrary mark decoder. Only the exclusive end
and shape are inputs in low memory. The high read set excludes the mark. -/
theorem record_exact (f : Bits B → α) {t : Bits (recordBits B p k)}
    (lo : 256 < q) (hi : q+recordBits B p k ≤ W.hi)
    (wide : (k+1)*(p+1) ≤ (W.env 0).width) (args : RecordArgs m q B p k)
    (tags : TaggedOn m q t (routeCells q B p k)) :
    ∃ v, Checked W recordText m v (recordTicks p k) recordWrites (routeCells q B p k) ∧
      RecordResult v q (RouteWord.route (readRecord p f k t)) := by
  obtain ⟨s, seed, cur, one⟩ := seed_exact (R := routeCells q B p k) lo hi args
  have data := tags.keep (v := s) (by
    intro x hx
    have := mem_rg.mp hx
    exact record_frame seed.frame x (by omega))
  have width := (seed.frame 202 (by decide)).trans args.width
  have fit : Nat.size 0 + (k+1)*(p+1) ≤ (W.env 0).width := by simpa using wide
  obtain ⟨y, scan, done⟩ := digits_exact f lo hi fit one width cur data
  have endMark : q+B ≤ W.hi := by rw [recordBits_eq] at hi; omega
  have mark := (scan.frame 201 (by decide)).trans ((seed.frame 201 (by decide)).trans args.mark)
  obtain ⟨z, skip, result⟩ := skip_exact (R := routeCells q B p k) lo endMark mark
    ((scan.frame 26 (by decide)).trans one) done
  refine ⟨z, seed.seq ((scan.mono digit_sub (Finset.Subset.refl _)).seq skip), ?_⟩
  simpa only [recordValue, Nat.mul_zero, Nat.add_zero] using result

/-- Ordinary resident-tape interface for composition. -/
theorem record_runs (f : Bits B → α) {t : Bits (recordBits B p k)}
    (lo : 256 < q) (hi : q+recordBits B p k ≤ W.hi)
    (wide : (k+1)*(p+1) ≤ (W.env 0).width) (args : RecordArgs m q B p k)
    (tags : Resident m q t) :
    Runs W recordText m (recordTicks p k) recordWrites
      (fun v => RecordResult v q (RouteWord.route (readRecord p f k t))) := by
  obtain ⟨_, path, res⟩ := record_exact f lo hi wide args (tagged_on tags)
  exact path.toExactRun.runs res

#print axioms record_exact
#print axioms record_runs

end CVPRelease.RouteTape
