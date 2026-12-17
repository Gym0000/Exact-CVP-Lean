import ExactCVP.ReleasePivotFrontLayout

/-! # A deterministic return with the original source row and caller frame -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open Pivot (active pivot)

/-- The high write intervals have lengths a, a² and n². The gaps left
by a short active prefix are outside even the transient write set. -/
noncomputable def sourceWrites (F r n a : ℕ) :=
  Pivot.Scan.footprint F (F+r) a ∪ PivotUse.area (dst F r) n n

noncomputable def writes (F r n a : ℕ) := setupWrites ∪ sourceWrites F r n a

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ} {s u : Mem}

theorem source_reg {r a x : ℕ} (high : 258 ≤ F) (lo : 99 < x) (hi : x < 256) :
    x ∉ sourceWrites F r n a := by
  simp [sourceWrites,Pivot.Scan.footprint,Pivot.Scan.area,
    LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,PivotUse.area,dst,
    show ctl = 256 from rfl]
  omega

theorem high_write {r a x : ℕ} (hx : 257 ≤ x) (mem : x ∈ writes F r n a) :
    (F ≤ x ∧ x < F+a) ∨ (F+r ≤ x ∧ x < F+r+a*a) ∨
      (dst F r ≤ x ∧ x < stop F r n) := by
  simp [writes,setupWrites,sourceWrites,Pivot.Scan.footprint,Pivot.Scan.area,
    LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,PivotUse.area,
    show ctl = 256 from rfl] at mem
  unfold stop
  omega

/-- Facts that already hold at every intermediate step. -/
structure Kept (h : Entry F src w i z s) (u : Mem) : Prop where
  header : ∀ x, 240 ≤ x → x < 256 → u x = s x
  below : ∀ x, 257 ≤ x → x < F → u x = s x
  ptr : u 53 = src
  row : Edge.RowAt u src z
  vecGap : ∀ x, F + active z ≤ x → x < F + (n-i.val) → u x = 0
  matGap : ∀ x, F + (n-i.val) + active z * active z ≤ x → x < dst F (n-i.val) → u x = 0
  clean : Guest.Clean (stop F (n-i.val) n) u

theorem kept (h : Entry F src w i z s)
    (fr : SameOutside (writes F (n-i.val) n (active z)) s u) : Kept h u := by
  have high := h.high
  have sep := h.sep
  have above := h.above
  have len := Pivot.active_le z
  have sq := Nat.mul_le_mul len len
  have below (x : ℕ) (lo : 257 ≤ x) (hi : x < F) : u x = s x := by
    apply fr
    intro mem
    have hh := high_write lo mem
    unfold dst at hh
    omega
  refine ⟨?_,below,?_,?_,?_,?_,?_⟩
  · intro x lo hi
    apply fr
    rw [writes,Finset.mem_union]
    exact fun e => e.elim (by simp [setupWrites]; omega) (source_reg high (by omega) hi)
  · refine (fr 53 ?_).trans h.ptr
    simp [writes,setupWrites,sourceWrites,Pivot.Scan.footprint,Pivot.Scan.area,
      LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,PivotUse.area,dst,
      show ctl = 256 from rfl]
    omega
  · exact fun j => (below _ (by omega) (by omega)).trans (h.row j)
  · intro x lo hi
    refine (fr x ?_).trans (h.clean x (by omega))
    intro mem
    have hh := high_write (by omega) mem
    unfold dst at hh
    omega
  · intro x lo hi
    refine (fr x ?_).trans (h.clean x (by omega))
    intro mem
    have hh := high_write (by omega) mem
    omega
  · intro x lo
    unfold stop dst at lo
    refine (fr x ?_).trans (h.clean x (by omega))
    intro mem
    have hh := high_write (by omega) mem
    unfold stop dst at hh
    omega

/-- A caller carrying the shared flag header can immediately reuse it. -/
theorem Kept.flag {c : CVP.Parameters.Schedule} {L m : ℕ} {D : ℤ} {b : FlagLayout.Bases}
    {h : Entry F src w i z s} (keep : Kept h u)
    (old : FlagLayout.Header c L m n D b i.val s) :
    FlagLayout.Header c L m n D b i.val u := by
  cases old
  constructor <;> rw [keep.header _ (by decide) (by decide)] <;> assumption

/-- The materialized square includes the exact C5 ports, determinant and width.
Register 239 names the first cell following that square. -/
structure Result (h : Entry F src w i z s) (u : Mem) : Prop extends Kept h u where
  out : PivotUse.Materialized h.c5 (dst F (n-i.val)) u
  next : u 239 = stop F (n-i.val) n

theorem Result.read {h : Entry F src w i z s} (res : Result h u) :
    u 200 = n ∧ u 201 = i.val ∧ u 202 = dst F (n-i.val) ∧
    u 50 = active z ∧ u 51 = F ∧ u 52 = (F+(n-i.val) : ℕ) ∧
    Edge.TableAt u (u 202).toNat (FlagStep.block i (pivot z)) ∧
    u 239 = u 202 + (n:ℤ)*n ∧ Guest.Clean (u 239).toNat u := by
  have hdr := res.out.header
  have port := res.out.ports
  refine ⟨hdr.dim,hdr.cut,hdr.dst,port.rank,port.vector,port.matrix,?_,?_,?_⟩
  · rw [hdr.dst,Int.toNat_natCast]
    exact res.out.stored
  · rw [res.next,hdr.dst,stop,Nat.cast_add,Nat.cast_mul]
  · rw [res.next,Int.toNat_natCast]
    exact res.clean

theorem result {v : Mem} {h : Entry F src w i z s} (pre : Ready h v)
    (fst : SameOutside setupWrites s v)
    (snd : SameOutside (sourceWrites F (n-i.val) n (active z)) v u)
    (out : PivotUse.Materialized h.c5 (dst F (n-i.val)) u) : Result h u :=
  ⟨kept h (fst.union_trans snd),out,
    (snd 239 (source_reg h.high (by decide) (by decide))).trans pre.next⟩

/-- Composable deterministic RAM contract. -/
theorem runs (h : Entry F src w i z s) :
    Runs (window F (n-i.val) n w) text s (ticks n w)
      (writes F (n-i.val) n (active z)) (Result h) := by
  obtain ⟨first,ready⟩ := prepare h
  have tail := PivotUse.source_run h.block ready.header ready.loaded h.nonzero h.wide
  obtain ⟨v,k,path,bound,out,fr,pre⟩ := tail
  exact ⟨v,7+k,first.steps.seq path,(Nat.add_le_add_left bound 7).trans h.budget,
    result ready first.frame fr out,first.frame.union_trans fr,
    prefixIn_seq first.steps first.writes pre⟩

#print axioms high_write
#print axioms kept
#print axioms Kept.flag
#print axioms Result.read
#print axioms runs

end CVPRelease.PivotFront
