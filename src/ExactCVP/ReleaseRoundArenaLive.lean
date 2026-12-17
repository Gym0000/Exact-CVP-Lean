import ExactCVP.ReleaseRoundArenaPath

/-!
# Live operands of an arbitrary later trial

The one-time cache outlives every completed answer. Its packed input,
chart and two ports are recovered through the Begin frame. No guarantee
on the old temporary Gram registers or the previous answer is used.
-/
namespace CVPRelease.RoundArena

open LinftySVP.Algorithm (State Program Memory bits)
open Spec (Coeff)
open RoundImage (Core Begin)
open GramScale (columns rhs)
open ColdCache (chart finish)

variable {m n L F d inc a b w f : ℕ} {p : Plan} {r : Core m n} {rs : List TurnTable.Request}
    {old : Option (Coeff n)} {z s y v : State} {P : Program} {u : Memory}

theorem Started.action_count (h : Started p L r z y) :
    (RoundImage.actions r).length = (z.mem 151).toNat ∧
    (RoundImage.actions r).length ≤ TrialTable.capacity r.c n L ∧
    (RoundImage.actions r).length.size ≤ p.width r.c n L ∧
    ((TurnTable.read r.source).map (TrialFold.fee r.growth)).sum = r.charge r.script := by
  have eq : (RoundImage.actions r).length = r.script.length := by
    rw [RoundImage.actions,TurnTable.actions,TurnTable.decode,List.length_map,h.readback]
  rw [eq,h.length,h.readback]
  exact ⟨rfl,h.cap,h.address (h.count_le.trans (Nat.le_add_right ..)),rfl⟩

structure ColdInput (p : Plan) (L : ℕ) (r : Core m n) (f : ℕ) (u : Memory) : Prop where
  high : 265 ≤ f
  cols : u 226 = (f:ℤ)
  cachePtr : u 227 = (chart f m n:ℤ)
  top : chart f m n + CacheRAM.cells n = r.floor
  colBits : bits (u 226) ≤ p.width r.c n L
  cacheBits : bits (u 227) ≤ p.width r.c n L
  packed : GramRAM.Packed u f (columns r.B r.t) (rhs r.B r.t)
  cache : CacheRAM.Materialized (chart f m n) (LevelReuse.prepare r.B r.t) u

theorem ColdInput.read (h : ColdInput p L r f u) :
    ColdCache.readCache u n = LevelReuse.prepare r.B r.t ∧
    ColdCache.readBasis u m n = r.B ∧ ColdCache.readTarget u m n = r.t := by
  apply ColdCache.observed
  · rw [h.cols,Int.toNat_natCast]; exact h.packed
  · rw [h.cachePtr,Int.toNat_natCast]; exact h.cache

/-- Every list call sees the original column bank before the chart,
and both end before the current frame. The frame can overwrite 257. -/
theorem Started.cold_input (book : Started p L r z y)
    (cache : CacheRun P z s a b r.B r.t) (hd : Header P w s y)
    (e : Begin r rs d F inc old v) :
    ColdInput p L r (z.mem 212).toNat v.mem := by
  let f := (z.mem 212).toNat
  have out := cache.execution.result
  obtain ⟨j,first⟩ := book.start.tail
  have start : z.mem 150 = (j:ℤ) :=
    (out.low _ (by unfold ColdCache.held; decide)).symm.trans
      ((hd.same 150 (by decide) (by decide)).symm.trans first.table.base)
  have lo : 265 ≤ f := by
    have eq := book.tableEnd
    rw [start,Int.toNat_natCast] at eq
    exact first.high.trans ((Nat.le_add_right ..).trans_eq eq)
  have field (i : ℕ) (hi : i = 226 ∨ i = 227) : v.mem i = s.mem i := by
    rw [e.tail.old.regs _ (by unfold RoundImage.fixed; omega),book.source]
    exact hd.same _ (by omega) (by omega)
  have same (i : ℕ) (low : 265 ≤ i) (lt : i < r.floor) : v.mem i = s.mem i := by
    rw [e.tail.old.high i low lt,book.source]
    exact hd.same _ (by omega) (by omega)
  have packedEnd : f+(n*m+m) ≤ chart f m n := by
    unfold chart ColdCache.residual RawCache.base
    rw [Nat.succ_mul]
    omega
  have top : chart f m n + CacheRAM.cells n = r.floor := book.cache.symm
  have startBits := book.address (book.frontier.trans (Nat.le_add_right ..))
  have endBits := book.address (i := chart f m n)
    (((Nat.le_add_right ..).trans_eq top).trans (Nat.le_add_right ..))
  have cols := (field 226 (Or.inl rfl)).trans out.cols
  have ptr := (field 227 (Or.inr rfl)).trans out.cachePtr
  refine ⟨lo,cols,ptr,top,?_,?_,?_,?_⟩
  · rw [cols,Setup.bits_nat]; exact startBits
  · rw [ptr,Setup.bits_nat]; exact endBits
  · change GramRAM.Packed v.mem f _ _
    intro i hi k
    have := Nat.mul_le_mul_right m hi
    exact (same _ (by omega) (by omega)).trans (out.packed i hi k)
  · apply WarmClear.Caches.keep_cache out.cache
    intro i low lt
    change chart f m n ≤ i at low
    exact same i (by omega) (lt.trans_eq top)

#print axioms Started.action_count
#print axioms ColdInput.read
#print axioms Started.cold_input

end CVPRelease.RoundArena
