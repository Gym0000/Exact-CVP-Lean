import ExactCVP.ReleaseEmptyTreePrepare

/-! # The matrix experiment followed by the physical reserve and restoration -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

namespace Args
variable (a : Args)

def prepTicks := 8 + MatrixDraw.ticks a.draw + 19

def prepTime (pc : ℕ) :=
  ZeroMarks.rate a.window (pc+8)*8 +
  MatrixDraw.timeBudget a.n a.j (RouteKeysRAM.Table.bitCount a.p)
    (RouteKeysRAM.Table.bitCount (pc+8)) + ZeroMarks.rate a.window (pc+135)*19

end Args

abbrev Direct (a : Args) (P : Program) (s z : State) (t : Text) (k : ℕ) (E : Finset ℕ) :=
  PickRow.Charged a.window P t s z k k (ZeroMarks.rate a.window (s.pc+k)*k) E

variable {a : Args} {P : Program} {s z : State} {v : a.Matrix → State}

theorem direct {m : Memory} {t : Text} {k : ℕ} {E : Finset ℕ}
    (path : Edge.ExactRun a.window t s.mem m k E) (size : (lowered t).size = k)
    (free : coinFree (lowered t) = true) (live : s.halted = false)
    (site : At P s.pc (image t s.pc)) :
    ∃ z, z.mem = m ∧ Direct a P s z t k E := by
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path.steps path.frame path.writes
  exact ⟨z,mem,ret.charge free le_rfl (by rw [size,ZeroMarks.rate_eq]) site⟩

/-- The state before the online code is indexed by the *actual* draw.
Both fixed deterministic intervals carry their instruction traces. -/
structure Prepared (P : Program) (s : State) (a : Args) (v : a.Matrix → State) : Prop where
  input : Input a s.mem
  calls : ∃ w ret, Direct a P s w (move save) 8 (Transfers.touched save) ∧
    MatrixDraw.Contract a.draw P w ret ∧
    ∀ M, Drawn a M (ret M).mem ∧ Direct a P (ret M) (v M) bridge 19 bridgeWrites
  ready : ∀ M, Ready a M (v M).mem

theorem prepared (h : Input a s.mem) (live : s.halted = false)
    (site : At P s.pc (image prepare s.pc)) : ∃ v, Prepared P s a v := by
  obtain ⟨m,e,entry,saved⟩ := save_exact h
  obtain ⟨w,mem,first⟩ := direct e rfl rfl live site.first.first
  subst m
  have high : 265 ≤ a.draw.p := h.high
  have installed : At P w.pc (MatrixDraw.code w.pc) := first.pc ▸ site.first.second
  obtain ⟨ret,draw⟩ := MatrixDraw.spec (by omega) entry first.live installed
  have cont (M : a.Matrix) : ∃ z, Drawn a M (ret M).mem ∧
      Direct a P (ret M) z bridge 19 bridgeWrites ∧ Ready a M z.mem := by
    obtain ⟨pc,on,res,stride,fr,_⟩ := draw.returned M
    have d := after_draw h saved first.frame fr res stride
    obtain ⟨v,p,ready,_⟩ := bridge_exact h.high d
    have tail : At P (ret M).pc (image bridge (ret M).pc) := by
      rw [pc,first.pc]
      exact site.second
    obtain ⟨z,mz,last⟩ := direct p bridge_size rfl on tail
    exact ⟨z,d,last,mz.symm ▸ ready⟩
  choose v done using cont
  exact ⟨v,h,⟨w,ret,first,draw,fun M => ⟨(done M).1,(done M).2.1⟩⟩,fun M => (done M).2.2⟩

namespace Prepared
variable (r : Prepared P s a v)
include r

theorem run_eq : run P a.prepTicks s = (MatrixDraw.law a.d a.r).map v := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  rw [Args.prepTicks,Nat.add_assoc,first.resume,draw.resume]
  exact congrArg (MatrixDraw.law a.d a.r).bind (funext fun M => (last M).2.returned)

theorem written : WritePrefix P s a.prepTicks (prepWrites a) := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  have full : run P (8+MatrixDraw.ticks a.draw) s = (MatrixDraw.law a.d a.r).map ret := by
    rw [first.resume,draw.physical]
  have pre : WritePrefix P s (8+MatrixDraw.ticks a.draw) (startWrites a) :=
    writePrefix_append first.returned (writePrefix_mono first.stores Finset.subset_union_left)
      (writePrefix_mono draw.written Finset.subset_union_right)
  exact Pilot.B.drawWritePrefix_map full (writePrefix_mono pre Finset.subset_union_left)
    (fun M => writePrefix_mono (last M).2.stores Finset.subset_union_right)

theorem frame (M : a.Matrix) : SameOutside (prepWrites a) s.mem (v M).mem := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  exact (first.frame.union_trans (draw.returned M).2.2.2.2.1).union_trans (last M).2.frame

theorem pc (M : a.Matrix) : (v M).pc = s.pc+135 := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  rw [(last M).2.pc,(draw.returned M).1,first.pc]
  rfl

theorem live (M : a.Matrix) : (v M).halted = false := by
  obtain ⟨_,_,_,_,last⟩ := r.calls
  exact (last M).2.live

theorem time (M : a.Matrix) : (v M).time ≤ s.time + a.prepTime s.pc := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  have d := (draw.returned M).2.2.2.2.2.2
  have pc : w.pc = s.pc+8 := first.pc
  have mid : (ret M).pc+19 = s.pc+135 := by rw [(draw.returned M).1,pc]
  have t := (last M).2.cost
  rw [mid] at t
  rw [pc] at d
  rw [Args.prepTime,RouteKeysRAM.Table.bitCount_eq,RouteKeysRAM.Table.bitCount_eq]
  change (ret M).time ≤ w.time + MatrixDraw.timeBudget a.n a.j a.p.size (s.pc+8).size at d
  have := first.cost
  omega

theorem stage :
    Stage P s (a.prepTicks+a.prepTime s.pc) (MatrixDraw.law a.d a.r)
      (fun M z => Ready a M z.mem ∧ z.pc = s.pc+135 ∧ z.halted = false ∧
        SameOutside (prepWrites a) s.mem z.mem)
      (TapeRAM.exits (MatrixDraw.law a.d a.r) v a.prepTicks) := by
  refine ⟨Flow.exact_run r.run_eq (Nat.le_add_right ..),TapeRAM.exits_value ..,?_⟩
  intro x hx
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨⟨r.ready M,r.pc M,r.live M,r.frame M⟩,
    (r.time M).trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

end Prepared

theorem prepare_prefix (h : Input a s.mem) : PrefixIn prepare s.mem a.prepTicks (prepWrites a) := by
  intro H y eq live site
  obtain ⟨v,r⟩ := prepared (a := a) (s := y) (eq.symm ▸ h) live site
  exact r.written

#print axioms Args.prepTime
#print axioms prepared
#print axioms Prepared.stage
#print axioms prepare_prefix
end CVPRelease.EmptyTree
