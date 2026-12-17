import ExactCVP.ReleasePivotUseRead

/-!
# From a resident C5 completion to the whole integer block
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)

/-- 200 = n, 201 = cut, 202 = block destination. The C5 registers are unchanged. -/
def blockText : Text := Grid.text ⟨200,by decide⟩ ⟨202,by decide⟩ Read.code
def blockTicks (n : ℕ) := Grid.ticks n n Read.cost

variable {W : Window} {n a p : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {l : Layout W (active z)} {s u : Mem}

structure BlockLayout (l : Layout W a) (p n : ℕ) : Prop where
  above : 257 < p
  room : p+n*n ≤ W.hi
  vec : apart l.vec a p (n*n)
  mat : apart l.mat (a*a) p (n*n)

structure Header (p : ℕ) (i : Fin n) (s : Mem) : Prop where
  dim : s 200 = n
  cut : s 201 = i.val
  dst : s 202 = p

theorem BlockLayout.space (lay : BlockLayout l p n) : Space W p n n := by
  have h := Nat.le_mul_self n
  have := lay.room
  exact ⟨lay.above,lay.room,by omega,by omega⟩

theorem keep_table {m d q : ℕ} {A : Split.IntTable m d} (h : TableAt s q A)
    (high : 257 < q) (sep : apart q (m*d) p (a*n)) (fr : SameOutside (area p a n) s u) :
    TableAt u q A := by
  intro r j
  have := Edge.flat_bound r j
  unfold apart at sep
  exact (fr _ (by simp [area,show ctl = 256 from rfl]; omega)).trans (h r j)

theorem keep_ports (lay : BlockLayout l p n) (port : Ports l (input z) s)
    (fr : SameOutside (area p n n) s u) : Ports l (input z) u := by
  have := lay.above
  have low (x : ℕ) (hx : x ≤ 52) := fr x (by simp [area,show ctl = 256 from rfl]; omega)
  refine ⟨(low 50 (by decide)).trans port.rank, (low 51 (by decide)).trans port.vector,
    (low 52 le_rfl).trans port.matrix, ?_⟩
  intro j
  have sep := lay.vec
  unfold apart at sep
  have := l.above
  exact (fr _ (by simp [area,show ctl = 256 from rfl]; omega)).trans (port.entry j)

theorem Header.keep (h : Header p i s) (lay : BlockLayout l p n)
    (fr : SameOutside (area p n n) s u) : Header p i u :=
  ⟨(fr _ (Grid.outside lay.space (by decide) (by decide))).trans h.dim,
   (fr _ (Grid.outside lay.space (by decide) (by decide))).trans h.cut,
   (fr _ (Grid.outside lay.space (by decide) (by decide))).trans h.dst⟩

theorem block_value (port : Ports l (input z) s)
    (st : Stored s l.mat (C5.completion (input z))) (r j : Fin n) :
    FlagStep.block i (pivot z) r j = value s l.mat i.val (active z) r.val j.val := by
  rw [← Pivot.readPivot_eq port st, view, port.rank, port.matrix, Int.toNat_natCast, Int.toNat_natCast]

theorem block_width (hz : z ≠ 0) (port : Ports l (input z) s)
    (st : Stored s l.mat (C5.completion (input z))) :
    FitsTable (pivotWidth z) (FlagStep.block i (pivot z)) := by
  intro r j
  rw [block_value port st,value]
  split
  next h =>
    obtain ⟨x,y,eq⟩ := location_valid (b := l.mat) h.1 h.2
    rw [eq,st x y]
    exact completion_width hz x y
  · split
    · change 1 ≤ _
      exact Nat.le_add_right ..
    · exact Nat.zero_le _

theorem block_computes (lay : BlockLayout l p n) (h : Header p i s)
    (port : Ports l (input z) s) (st : Stored s l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (wide : pivotWidth z ≤ (W.env 0).width) :
    Grid.Computes W p s (FlagStep.block i (pivot z)) Read.code Read.cost := by
  intro r j v fr row col one
  have port' := keep_ports lay port fr
  have st' : Stored v l.mat (C5.completion (input z)) :=
    keep_table (A := C5.completion (input z)) st l.matrixAbove lay.mat fr
  have eq := block_value port' st' r j
  have width := (block_width hz port st r j).trans wide
  have cap := Pivot.active_le z
  rw [eq] at width ⊢
  exact (Read.run lay.space (by omega) r.isLt j.isLt l.matrixAbove l.room
    port'.rank port'.matrix one row col (h.keep lay fr).cut width).result fun _ _ out => ⟨out,width⟩

structure Materialized (l : Layout W (active z)) (p : ℕ) (u : Mem) : Prop where
  header : Header p i u
  ports : Ports l (input z) u
  completion : Stored u l.mat (C5.completion (input z))
  decoded : readPivot (n-i.val) u = pivot z
  stored : Stored u p (FlagStep.block i (pivot z))
  fits : FitsTable (pivotWidth z) (FlagStep.block i (pivot z))
  unit : IsUnit (FlagStep.block i (pivot z)).det

/-- The only data required in high memory are the original resident ports
and C5 matrix. In particular no hypothesis mentions the old output words. -/
theorem block_run (lay : BlockLayout l p n) (h : Header p i s)
    (port : Ports l (input z) s) (st : Stored s l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (wide : pivotWidth z ≤ (W.env 0).width) :
    Runs W blockText s (blockTicks n) (area p n n) (Materialized l p) := by
  apply (Grid.run (rows := 200) (dst := 202) lay.space (by decide) (by decide)
    h.dim h.dst h.dim (block_computes lay h port st hz wide)).result
  intro v fr out
  have ports := keep_ports lay port fr
  have saved : Stored v l.mat (C5.completion (input z)) :=
    keep_table (A := C5.completion (input z)) st l.matrixAbove lay.mat fr
  exact ⟨h.keep lay fr,ports,saved,Pivot.readPivot_eq ports saved,out,block_width hz port st,
    by rw [FlagStep.block_det]; exact Pivot.pivot_unit z⟩

theorem block_ticks (n : ℕ) : blockTicks n = 39*n*n + 9*n + 7 := by
  unfold blockTicks Grid.ticks Read.cost
  ring

theorem block_coinFree : RSA.Machine.Primitives.coinFree (lowered blockText) = true := by
  decide +kernel

#print axioms blockText
#print axioms block_run
#print axioms block_coinFree
end CVPRelease.PivotUse
