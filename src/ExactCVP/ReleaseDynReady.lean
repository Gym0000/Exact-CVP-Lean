import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseGreedy
import ExactCVP.ReleaseEdge

/-! # Invariants for a single runtime-counted SVP call site -/
namespace CVPRelease.Dyn
open LinftySVP.Algorithm (Program State Memory)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open SVPBoost (Ready Reply)
open CVPRelease.Flow
open Spec (Basis Coeff svpBits)

variable {H S : Program} {pc p F out d m n k base loc : ℕ}
    {s t : State} {x : List Bool}

/-- The jump uses the physical remaining-shot count. No write occurs. -/
theorem unchanged (start : Ready F p out d n s x)
    (well : LinftySVP.Algorithm.WellFormed t) (live : t.halted = false)
    (mem : t.mem = s.mem) : Ready F p out d n t x := by
  refine ⟨⟨⟨⟨live,well,?_,?_,start.high,start.low,start.fits,?_,?_,?_⟩,
    ?_,start.above,start.room⟩,start.aboveControl,start.pos,start.rank,?_,?_,start.sep,start.array⟩,
    ?_,?_⟩ <;> rw [mem]
  · exact start.bank
  · exact start.ptr
  · exact start.header
  · exact start.tags
  · exact start.clean
  · exact start.dest
  · exact start.expected
  · exact start.dst
  · exact start.saved
  · exact start.zero

def head (pc after : ℕ) (n : ℕ) := if n = 0 then after else pc

/-- Start at the decoder for a nonempty suffix, or directly at the
caller continuation when the final conditional transfer falls through. -/
structure Cursor (pc after F p out d n K : ℕ) (x : List Bool) (k : ℕ) (s : State) : Prop where
  start : Ready F p out d n s x
  here : s.pc = head pc after k
  count : s.mem 125 = (k:ℤ)
  enough : k ≤ K
  space : ∃ a : ℕ, s.mem 126 = (a:ℤ) ∧ 258 ≤ a ∧ a+k*n ≤ p

/-- One more contiguous row is committed in the caller's memory. The
optional reply itself remains in the mathematical history of the run. -/
structure Wrote (s : State) (y : Exit (Reply n)) : Prop where
  ptr : y.state.mem 126 = s.mem 126 + (n:ℤ)
  cells : Edge.RowAt y.state.mem (s.mem 126).toNat (y.value.getD 0)
  prior : ∀ a, 258 ≤ a → a < (s.mem 126).toNat → y.state.mem a = s.mem a

theorem repeated (one : PMF (Option (Coeff n))) (k : ℕ) :
    (List.replicate k ()).mapM (fun _ => one) = Greedy.draw one k := by
  induction k with
  | zero => rw [List.replicate_zero,List.mapM_nil,Greedy.draw]
  | succ k ih => rw [List.replicate_succ,List.mapM_cons,Greedy.draw,ih]; rfl

theorem tape_law (S : Program) (Q : Basis m n) (T k : ℕ) :
    (List.replicate k ()).mapM (fun _ => Decode.kernel S (svpBits Q) T n) =
      SVPBoost.tapes S Q T k := by
  rw [repeated]
  induction k with
  | zero => rw [Greedy.draw,SVPBoost.tapes_zero]; rfl
  | succ k ih => rw [Greedy.draw,SVPBoost.tapes_succ,ih]; rfl

/-- The row table has no permutation or deduplication step. -/
def Stored (m : Memory) (base : ℕ) (xs : List (Reply n)) : Prop :=
  ∀ i : Fin xs.length, Edge.RowAt m (base+i.val*n) ((xs.get i).getD 0)

theorem rows {D : Traverse.Body Unit (Reply n)}
    (save : ∀ i s y, D.returned i s y → Wrote s y)
    {is : List Unit} {z : Exit (List (Reply n))} (path : Traverse.Path D is s z)
    (lo : 258 ≤ base) (ptr : s.mem 126 = (base:ℤ)) :
    Stored z.state.mem base z.value ∧
    z.state.mem 126 = ((base+is.length*n : ℕ):ℤ) ∧
    ∀ i, 258 ≤ i → i < base → z.state.mem i = s.mem i := by
  induction path generalizing base with
  | nil =>
    refine ⟨fun i => Fin.elim0 i,?_,fun _ _ _ => rfl⟩
    simpa using ptr
  | @cons i is s y z turn _ ih =>
    have next := save i s y turn.post
    have step : y.state.mem 126 = ((base+n : ℕ):ℤ) := by rw [next.ptr,ptr,Nat.cast_add]
    obtain ⟨later,last,fr⟩ := ih (base:=base+n) (by omega) step
    have early := next.prior
    rw [ptr, Int.toNat_natCast] at early
    refine ⟨?_,?_,fun j h jlt => (fr j h (by omega)).trans (early j h jlt)⟩
    · change Stored z.state.mem base (y.value::z.value)
      intro j
      cases j using Fin.cases with
      | zero =>
        have hit := next.cells
        rw [ptr,Int.toNat_natCast] at hit
        intro r
        simpa using (fr _ (by omega : 258 ≤ base+r.val)
          (by omega : base+r.val < base+n)).trans (hit r)
      | succ j =>
        change Edge.RowAt z.state.mem (base+(j.val+1)*n) ((z.value.get j).getD 0)
        rw [Nat.succ_mul, Nat.add_comm (j.val*n), ← Nat.add_assoc]
        exact later j
    · change z.state.mem 126 = ((base+(is.length+1)*n:ℕ):ℤ)
      rw [last,Nat.succ_mul, Nat.add_assoc, Nat.add_comm n]

end CVPRelease.Dyn
