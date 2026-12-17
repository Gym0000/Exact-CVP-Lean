import ExactCVP.ReleaseMoveStreamTrace

/-! # Joint readback from the last memory, including earlier rows and tapes -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}

/-- Project the underlying memory function directly. -/
def readRow (a : ℕ → ℤ) (o n : ℕ) : Coeff n := fun i => a (o+i.val)

def readTape (P n h : ℕ) (a : ℕ → ℤ) : NetTape.Tape n h :=
  fun i => decide (a (P+i.val) = 2)

theorem readRow_eq (a : Memory) (o n : ℕ) : readRow a o n = Edge.rowView a o n := rfl
theorem readTape_eq (P n h : ℕ) (s : State) :
    readTape P n h s.mem = MoveOne.sample P n h s := rfl

/-- Row-major view of exactly the output interval. A zero stride still
reads one empty vector per iteration. -/
def read (a : ℕ → ℤ) (n : ℕ) : ℕ → ℕ → List (Coeff n)
  | _, 0 => []
  | o, k+1 => readRow a o n :: read a n (o+n) k
termination_by structural _ k => k

/-- Recover the chronological tapes from the final memory, using the plan
to skip a variable length allocation. No label is an input to this reader. -/
def tapes (A : Basis m n) (h : ℕ) (s : ℕ → ℤ) : ℕ → ℕ → List (NetTape.Tape n h)
  | _, 0 => []
  | P, k+1 =>
    let x := readTape P n h s
    x :: tapes A h s (P + stride h (NetTape.prepare A h x)) k
termination_by structural _ k => k

theorem read_length (a : Memory) (n o k : ℕ) : (read a n o k).length = k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [read,List.length_cons,ih]

theorem read_get (a : Memory) (n o k i : ℕ) (hi : i < k) :
    (read a n o k)[i]'(by rw [read_length]; exact hi) = Edge.rowView a (o+i*n) n := by
  induction k generalizing o i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [read,readRow_eq]
    | succ i =>
      simp only [read,List.getElem_cons_succ]
      rw [ih _ _ (by omega),Nat.succ_mul,show o+n+i*n = o+(i*n+n) by omega]

def Kept (P b o n k : ℕ) (a t : Memory) : Prop :=
  ∀ i, 258 ≤ i → i < P → i ≠ b-1 → i ∉ rg o (k*n) → t i = a i

/-- This invariant is stated for an arbitrary suffix. In particular, the
old part below its base includes the outputs from every earlier iteration. -/
structure Stored (A : Basis m n) (X : Mat m n) (e : ℤ) (P b o h u k : ℕ)
    (s : State) (z : Exit (List (Label m n h))) : Prop where
  kept : Kept P b o n k s.mem z.state.mem
  rows : read z.state.mem n o k = z.value.map row
  bits : tapes A h z.state.mem P k = z.value.map Prod.fst
  ports : Ports (P + used z.value) b (o+k*n) u h 0 e X z.state.mem
  lower : k * (NetTape.length n h + 2) ≤ used z.value
  upper : used z.value ≤ k * MoveOne.increment h A

theorem Stored.cons (f : Event H S τ A X e b h u D pc P o k s y ν j)
    (rest : Stored A X e (P + stride h y.value.2.1) b (o+n) h u k y.state z) :
    Stored A X e P b o h u (k+1) s ⟨y.value::z.value,z.state,y.ticks+z.ticks⟩ := by
  have d := f.before.room
  have := d.scratch
  have := d.high
  have := d.sourceEnd
  have last := d.outputEnd
  have away := d.away
  rw [Nat.succ_mul] at last away
  rw [mem_rg] at away
  have lo := stride_ge h y.value.2.1
  have hi := f.limited
  have rowEq : Edge.rowView z.state.mem o n = row y.value := by
    funext i
    exact (rest.kept _ (by omega) (by omega) (by omega)
      (by rw [mem_rg]; omega)).trans (f.stored i)
  have tapeEq : MoveOne.sample P n h z.state = y.value.1 := by
    refine Eq.trans ?_ f.tape
    funext i
    have bound : i.val < NetTape.length n h := i.isLt
    rw [MoveOne.sample,MoveOne.sample,Draw.observe,Draw.observe,
      rest.kept _ (by omega) (by omega) (by omega) (by rw [mem_rg]; omega)]
  constructor
  · intro i hi lt ne out
    rw [Nat.succ_mul,mem_rg] at out
    exact (rest.kept i hi (by omega) ne (by rw [mem_rg]; omega)).trans
      (f.high i hi lt ne (by rw [mem_rg]; omega))
  · simp only [read,readRow_eq,List.map_cons,rowEq,rest.rows]
  · simp only [tapes,readTape_eq,List.map_cons,tapeEq,← f.finish.1,rest.bits]
  · simp only [used_cons,Nat.succ_mul,← Nat.add_assoc]
    rw [show o+k*n+n = o+n+k*n by omega]
    exact rest.ports
  · simp only [used_cons,Nat.succ_mul]
    have := rest.lower
    omega
  · simp only [used_cons,Nat.succ_mul]
    have := rest.upper
    omega

theorem stored (path : Traverse.Path (body H S τ A X e b h u D pc) xs s z)
    (p : Ports P b o u h xs.length e X s.mem) :
    Stored A X e P b o h u xs.length s z := by
  induction path generalizing P o with
  | nil =>
    refine ⟨fun _ _ _ _ _ => rfl,rfl,rfl,?_,?_,?_⟩
    · simpa only [used,List.foldr_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using p
    · simp [used]
    · simp [used]
  | cons turn _ ih =>
    obtain ⟨ν,j,f⟩ := (turn_cycle turn p).event
    exact Stored.cons f (ih f.ports)

theorem Run.stored (g : Run H S τ A X e P b o h u k s μ) (hz : z ∈ μ.support) :
    Stored A X e P b o h u k s z := by
  obtain ⟨v,init,_,p,y,path,rfl⟩ := g.visit hz
  have all := MoveStream.stored (P := P) (o := o) path (by rw [List.length_replicate]; exact p)
  rw [List.length_replicate] at all
  exact ⟨fun i hi lt ne out => (all.kept i hi lt ne out).trans
    (init_keep init.frame i (by omega) ne),all.rows,all.bits,all.ports,all.lower,all.upper⟩

end CVPRelease.MoveStream
