import ExactCVP.ReleaseGreedyGate

/-!
# Standalone randomized preprocessing from the public input tape

The final halt is an observer at the same address as the search fork
in the CVP compiler. The prefix contains exactly the same instructions.
No external triangle solver is needed for this theorem.
-/
namespace CVPRelease.GreedyMachine
open LinftySVP.Algorithm (Program State Memory init execute run loadBits WellFormed)
open CVPRelease.Flow
open CVP.Parameters (Schedule Cost HasRate)
open FlagImage (Stage Sites)
open LinkRate (scale_rate const_rate rank_rate length_rate)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open CVPBase (LLLState)

/-- The standalone continuation stops as soon as the rank counter is zero. -/
def stop : FlagImage.Fragments :=
  ⟨FlagStart.code,ProjectBatch.program,Update.program,fun _ _ _ _ => [.halt]⟩

def core (S : Program) := FlagImage.outer stop S

def program (c : Schedule) (S : Program) := ColumnRAM.fixed c ++ (core S ++ [.halt])

def common (c : Schedule) (S : Program) := ColumnRAM.fixed c ++ core S

theorem shared (r : SearchFork.Arms) (c : Schedule) (S Z : Program) :
    ∃ code, GreedyGate.link r c S Z = common c S ++ code := by
  let v := ColumnGate.prepend (FlagImage.body (GreedyGate.parts r)) c S Z
  let tail := (GreedyGate.parts r).tail c S Z (GreedyGate.next S)
  refine ⟨tail ++ PublicCopy.writebackCode (192+v.length),?_⟩
  change Ports.image c v = _
  unfold Ports.image common ColumnRAM.fixed
  rw [show v = ColumnRAM.code 192 ++ (core S ++ tail) by
    unfold v ColumnGate.prepend FlagImage.body
    rw [GreedyGate.exit]; rfl]
  simp only [List.append_assoc]

theorem common_length (c : Schedule) (S : Program) : (common c S).length = GreedyGate.next S := by
  rw [common,List.length_append,ColumnRAM.fixed_length]
  let r : SearchFork.Arms := ⟨fun _ => [.halt],fun _ _ _ _ => [.halt]⟩
  exact (FlagImage.tail_eq (GreedyGate.parts r) S).symm.trans (GreedyGate.exit r S)

theorem length (c : Schedule) (S : Program) : (program c S).length = 1604+16*S.length := by
  rw [program,← List.append_assoc,← common,List.length_append,common_length,GreedyGate.next]
  simp only [List.length_cons,List.length_nil]
  omega

def stage (c : Schedule) (S : Program) (U : Cost) :=
  let b := Update.plan c S
  FlagImage.total stop S U b.grow b.boot b.pre b.post

def fee (c : Schedule) (S : Program) (U : Cost) : Cost := fun n L =>
  64*L+153+ColumnRAM.budget c L + stage c S U n L

def allowance (c : Schedule) (S : Program) (U : Cost) : Cost :=
  fun n L => 3*(L+1)^2 + 2*(fee c S U n L+1)

variable {c : Schedule} {S H : Program} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {ρ : ℝ} {U : Cost}

theorem stage_rate (c : Schedule) (S : Program) (hr : 0 ≤ ρ) (hu : HasRate U ρ) :
    HasRate (stage c S U) ρ := by
  have bd := ProjectBatch.bounds c Update.space_rate (Update.price_rate S)
  have branch := FlagImage.guard_rate stop S
  have per := (bd.pre.raise hr).add ((FlagImage.pick_rate hr hu bd.grow stop S).add
    ((bd.post.add branch).raise hr))
  have loop := rank_rate.mul per
  rw [zero_add] at loop
  exact ((bd.boot.add branch).raise hr).add loop

theorem fee_rate (c : Schedule) (S : Program) (hr : 0 ≤ ρ) (hu : HasRate U ρ) :
    HasRate (fee c S U) ρ :=
  ((((scale_rate 64 length_rate).add (const_rate 153)).add (ColumnRAM.budget_rate c)).raise hr).add
    (stage_rate c S hr hu)

theorem allowance_rate (c : Schedule) (S : Program) (hr : 0 ≤ ρ) (hu : HasRate U ρ) :
    HasRate (allowance c S U) ρ :=
  ((scale_rate 3 (SvcRate.pow_rate (length_rate.add (const_rate 1)) 2)).raise hr).add
    (scale_rate 2 ((fee_rate c S hr hu).add ((const_rate 1).raise hr)))

/-- Read the scaled columns and integer change directly from the return
memory. This observation is not a unit-cost instruction. -/
def read (m n : ℕ) (v : Memory) : LLLState m n :=
  ⟨fun i j => GramInteger.unscale (v 243)
    (fun r : Fin m => v ((v 244).toNat+j.val*m+r.val)) i,
   fun i j => v ((v 245).toNat+i.val*n+j.val),0⟩

theorem contents (full : LinearIndependent ℚ A.col) {x : Tapes n} {a : FlagLayout.Bases}
    {z : State} (data : FlagImage.resident c A t x n a z) :
    read m n z.mem = replay A x n := by
  have rep := GramRebase.at_stage t x full n
  have mat : (read m n z.mem).basis = (replay A x n).basis := by
    ext i j
    change GramInteger.unscale (z.mem 243)
      (fun r : Fin m => z.mem ((z.mem 244).toNat+j.val*m+r.val)) i = _
    rw [data.header.den,data.header.cols,Int.toNat_natCast]
    have rows : (fun r : Fin m => z.mem (a.cols+j.val*m+r.val)) =
        GramRebase.current A t x n j := funext (data.columns j)
    rw [rows,GramScale.divide rep.pos (rep.point j)]
    rfl
  have change : (read m n z.mem).change = (replay A x n).change := by
    ext i j
    change z.mem ((z.mem 245).toNat+i.val*n+j.val) = _
    rw [data.header.change,Int.toNat_natCast]
    exact data.coeff i j
  have swaps : (read m n z.mem).swaps = (replay A x n).swaps :=
    (InputBounds.swaps_zero A x n).symm
  change LLLState.mk (read m n z.mem).basis (read m n z.mem).change (read m n z.mem).swaps = _
  rw [mat,change,swaps]

theorem sites (p : FlagImage.Fragments) (loc : Guest.Placed H 261 (FlagImage.outer p S)) :
    Sites p H S := by
  unfold FlagImage.outer at loc
  have f := Compile.placed_right loc
  have flag := Compile.placed_left f
  have q := Compile.placed_right f
  have batch := Compile.placed_right q
  have u := Compile.placed_right batch
  have back := Compile.placed_right u
  exact ⟨Compile.placed_left loc,flag 0 (by simp [FlagImage.guard]),
    flag 1 (by simp [FlagImage.guard]),Compile.placed_left q,
    Compile.placed_left batch,Compile.placed_left u,back 0 (by simp [FlagImage.repeatCode])⟩

#print axioms program
#print axioms common
#print axioms read
#print axioms shared
#print axioms contents
#print axioms allowance_rate
end CVPRelease.GreedyMachine
