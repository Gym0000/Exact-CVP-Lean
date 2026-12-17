import ExactCVP.ReleaseTinyFrontCalls

/-! # Invariants at every tick in the caller -/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open CacheRAM (Charged)
open LinftySVP.Algorithm (run_add)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {P : Program} {s b r z g u v : State}

/-- Reached states retain inputs at all times. Each published result
also persists through the remainder of this fragment. -/
structure Frame (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (s : Memory) (j : ℕ) (u : Memory) : Prop extends Protected a m n s u where
  outside : SameOutside (writes a m n) s u
  original : GramRAM.Packed u a.cols X y
  table : 1 + ProjectRows.ticks m n 0 ≤ j → Edge.TableAt u (q a m n) (Xrow X)
  scores : rowsTicks m n ≤ j → Scores a X y u
  cache : rowsTicks m n + RawCache.ticks m n ≤ j → Resident a X y D w u
  ready : prepareTicks m n ≤ j → Ready a X y D w u

namespace Calls

variable (p : Calls P s b r z g u v a X y D w A) {j : ℕ} {x : State}
include p

theorem ready_at (lay : Layout L m n a) (pos : 0 < n)
    (lo : prepareTicks m n ≤ j) (hi : j ≤ ticks m n) (hx : x ∈ (run P j s).support) :
    Ready a X y D w x.mem := by
  rw [← Nat.add_sub_of_le lo, run_add, p.prepare_law, PMF.pure_bind] at hx
  unfold ticks at hi
  exact p.adapt.result.keep lay pos (p.check.frame_at (by omega) hx)

theorem cache_at (lay : Layout L m n a) (pos : 0 < n)
    (lo : rowsTicks m n + RawCache.ticks m n ≤ j) (hi : j ≤ ticks m n)
    (hx : x ∈ (run P j s).support) : Resident a X y D w x.mem := by
  by_cases last : prepareTicks m n ≤ j
  · exact (p.ready_at lay pos last hi hx).toResident
  rw [← Nat.add_sub_of_le lo, run_add, p.cache_law, PMF.pure_bind] at hx
  unfold prepareTicks at last
  exact p.cached.after_adapter lay pos (p.adapt.frame_at (by omega) hx)

theorem scores_at (lay : Layout L m n a) (pos : 0 < n)
    (lo : rowsTicks m n ≤ j) (hi : j ≤ ticks m n) (hx : x ∈ (run P j s).support) :
    Scores a X y x.mem := by
  by_cases built : rowsTicks m n + RawCache.ticks m n ≤ j
  · exact (p.cache_at lay pos built hi hx).scores
  rw [← Nat.add_sub_of_le lo, run_add, p.rows_law, PMF.pure_bind] at hx
  exact p.save.result.preserved lay pos (p.cache.frame_at (by omega) hx)

theorem table_at (lay : Layout L m n a) (pos : 0 < n)
    (lo : 1 + ProjectRows.ticks m n 0 ≤ j) (hi : j ≤ ticks m n)
    (hx : x ∈ (run P j s).support) : Edge.TableAt x.mem (q a m n) (Xrow X) := by
  by_cases saved : rowsTicks m n ≤ j
  · exact (p.scores_at lay pos saved hi hx).table
  rw [← Nat.add_sub_of_le lo, run_add, run_add, p.reset.deterministic,
    PMF.pure_bind, p.project.deterministic, PMF.pure_bind] at hx
  unfold rowsTicks at saved
  have fr := p.save.frame_at (by omega) hx
  have table : Edge.TableAt r.mem (q a m n) (Xrow X) := (zero_cut X y) ▸ p.project.result.table
  have high := (regions lay pos).rowHigh
  intro i k
  exact (fr _ (by simp only [rawWrites, Finset.mem_insert, Finset.mem_singleton]; omega)).trans
    (table i k)

theorem current_at (header : Header c L m n D a n s.mem) (lay : Layout L m n a)
    (pos : 0 < n) (den : bits D ≤ w) (live : s.halted = false)
    (here : At P s.pc (program s.pc)) (hi : j ≤ ticks m n) (hx : x ∈ (run P j s).support) :
    Current a x.mem := by
  by_cases built : rowsTicks m n + RawCache.ticks m n ≤ j
  · have res := p.cache_at lay pos built hi hx
    exact ⟨res.cols, res.change⟩
  by_cases lo : rowsTicks m n ≤ j
  · rw [← Nat.add_sub_of_le lo, run_add, p.rows_law, PMF.pure_bind] at hx
    have old := rows_current header lay p.prepared.copy.path.frame
    exact cache_current p.save.result old den p.save.live p.cacheAt p.cache (by omega) hx
  · have image : At P s.pc (GramRAM.code rowsText s.pc) := here.first.first.first
    have pre := p.prepared.copy.path.writes P s rfl live image
    exact rows_current header lay (pre.frame j (by omega) x hx)

theorem frame_at (header : Header c L m n D a n s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (unused : Guest.Clean a.free s.mem)
    (pos : 0 < n) (den : bits D ≤ w) (live : s.halted = false) (here : At P s.pc (program s.pc))
    (hi : j ≤ ticks m n) (hx : x ∈ (run P j s).support) : Frame a X y D w s.mem j x.mem := by
  have fr := (p.path.writes P s rfl live here).frame _ hi _ hx
  have keep := preserve lay pos unused fr
  have cur := p.current_at header lay pos den live here hi hx
  exact ⟨⟨keep, cur.1.trans header.cols.symm, cur.2.trans header.change.symm⟩, fr,
    keep.packed lay data, fun lo => p.table_at lay pos lo hi hx,
    fun lo => p.scores_at lay pos lo hi hx, fun lo => p.cache_at lay pos lo hi hx,
    fun lo => p.ready_at lay pos lo hi hx⟩

end Calls

#print axioms Calls.ready_at
#print axioms Calls.cache_at
#print axioms Calls.scores_at
#print axioms Calls.table_at
#print axioms Calls.current_at
#print axioms Calls.frame_at
end CVPRelease.TinyFront
