import ExactCVP.ReleaseUpdatePrefix

/-! # Closing the size pass with the updated columns and the accumulated change -/
namespace CVPRelease.Update
open LinftySVP.Algorithm (Program State WellFormed)
open FlagLayout (Bases)
open FlagBank (Before Current)
open FlagImage (Local)
open CVP.Parameters (Schedule HasRate Cost)
open LinkRate (rank_rate const_rate mul_zero_rate)
open GramRebase (current stageWidth rawWidth)
open UpdateRows (intermediate priorChange stepChange width_le)
open Greedy (Tapes replay)
open Spec (Basis cvpBits)

variable {m n d p C I : ℕ} {A : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {H : Program} {a b : Bases} {i : Fin n} {s z u : State} {x old : Tapes n}

/-- Boundary after all correction columns. No bound on the stale data
in the temporary row is needed. -/
structure Second (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n)
    (a b : Bases) (s z : State) (p : ℕ) : Prop where
  well : WellFormed z
  live : z.halted = false
  old : Before a.free s.mem z.mem
  current : Current c (cvpBits A t).length (Twice.inputDen A t) b i.val
    (intermediate t x i A) (GramScale.rhs A t) (priorChange x i A) z.mem
  moved : a.free ≤ b.free
  low : b.free ≤ p
  next : z.mem 239 = ((p+n*n+n:ℕ):ℤ)
  clean : Guest.Clean (p+n*n+n) z.mem
  factor : Edge.TableAt z.mem p (stepChange t x i A)

def endFee (n C : ℕ) := (ScheduleRAM.budget 6 (n+C)).time

def suffixFee (pc n L C : ℕ) :=
  MulPhase.stageCost L n (rawWidth L) C pc + endFee n C

theorem suffix_rate {cap : Cost} (hc : HasRate cap 0) (pc : ℕ) :
    HasRate (fun n L => suffixFee pc n L (cap n L)) 0 := by
  have w := (rank_rate.add hc).add (const_rate 12)
  have tail := mul_zero_rate ((const_rate 28).add (VoteRate.power_rate w 2)) (const_rate 6)
  exact (MulPhase.rate GramRebase.raw_rate hc pc).add tail

theorem close (full : LinearIndependent ℚ A.col)
    (original : FlagImage.resident c A t old i.val a s)
    (h : Second c A t x i a b s z p)
    (limit : (MulPhase.next (p+n*n+n) m n).free ≤ C) (here : Guest.Placed H z.pc (suffix z.pc)) :
    let L := (cvpBits A t).length
    let endLoc := MulPhase.next (p+n*n+n) m n
    ∃ u, Local H z u (suffixFee z.pc n L C) ∧ u.pc = z.pc+135 ∧
      FlagImage.resident c A t x (i.val+1) endLoc u := by
  intro L endLoc
  unfold suffix at here
  have le := (width_le L).2
  have hx := (GramRebase.raw_small t x full i).2
  have hu : Edge.FitsTable (rawWidth L) (priorChange x i A) :=
    fun r j => (UpdateRows.pivot_width t x i full r j).trans le
  have hv : Edge.FitsTable (rawWidth L) (stepChange t x i A) :=
    fun r j => (UpdateRows.pass_width t x i full r j).trans ((width_le L).1.trans le)
  obtain ⟨v,mv,pc,out⟩ := MulPhase.apply_factor h.current true rfl h.next h.low
    (Nat.le_add_right ..) h.factor h.clean hx hu hv h.live h.well (Compile.placed_left here)
  have right := Compile.placed_right here
  rw [MulPhase.length,show MulSetup.ticks true + 120 = 129 from rfl] at right
  change v.pc = z.pc + 129 at pc
  rw [← pc] at right
  obtain ⟨u,call,done,state,clean,before⟩ := CommitFlag.commit out i.isLt right
  have all := h.old.seq before (h.moved.trans (h.low.trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
  rw [UpdateRows.update_basis t x i full,UpdateRows.update_change t x i full] at state
  have resident := FlagBank.put original all state clean
  have bound : p+n*n+n ≤ C := by rw [MulPhase.end_eq] at limit; omega
  have head := MulPhase.uniform (n:=n) (w:=rawWidth L) (InputBounds.input full t).rows
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans bound) (le_refl z.pc) true
  have tail := (ScheduleRAM.budget_mono (n:=6)
    (Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n)
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans limit))).2
  exact ⟨u,(relax mv head).join (relax call tail),by rw [done,pc],resident⟩

#print axioms close
#print axioms suffix_rate
end CVPRelease.Update
