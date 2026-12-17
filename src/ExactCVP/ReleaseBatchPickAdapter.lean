import ExactCVP.ReleaseShortestRAM
import ExactCVP.ReleaseDynRate
import ExactCVP.ReleaseScheduleRAM

/-! # Charged register transfer from the dynamic batch to the shortest-row selector -/
namespace CVPRelease.BatchPick
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Program State Memory addressBits bits)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open Spec (Basis Coeff svpBits)
open Split (IntTable)
open SVPBoost (Tape)

variable {H S : Program} {s t : State} {F p q a buf m n k w T : ℕ}
    {Q : Basis m n} {X : IntTable m n} {xs : Tape n}

def copyOps : Ops :=
  [.const ⟨20,by decide⟩ 0,
   .add ⟨126,by decide⟩ ⟨219,by decide⟩ ⟨20,by decide⟩,
   .add ⟨216,by decide⟩ ⟨218,by decide⟩ ⟨20,by decide⟩]

def transfer (pc : ℕ) : Program := code (block copyOps) pc
def touched : Finset ℕ := {20,126,216}

theorem transfer_length (pc : ℕ) : (transfer pc).length = 3 := rfl

theorem adapter (out : s.mem 218 = (buf:ℤ)) (count : s.mem 219 = (k:ℤ)) (room : buf ≤ F)
    (live : s.halted = false) (site : Guest.Placed H s.pc (transfer s.pc)) :
    ∃ t, Return H copyOps (F.size+k.size) 3 touched s t ∧
      t.mem 216 = (buf:ℤ) ∧ t.mem 126 = (k:ℤ) := by
  let B := F.size+k.size
  have fit : addressBits buf ≤ ((window B).env 0).width :=
    wide ((Nat.size_le_size room).trans (Nat.le_add_right ..))
  have left : addressBits k ≤ ((window B).env 0).width := wide (Nat.le_add_left ..)
  have safe : safeBlock (window B) copyOps s.mem := by
    simp [copyOps,safeBlock,safeOp,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,out,count,fit,left,zero_width]
    simp [window]
  have writes : writesIn touched copyOps s.mem := by
    simp [copyOps,touched,writesIn,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.writeAddress]
  have cert : Checked B copyOps s.mem (evalBlock copyOps s.mem) touched := ⟨safe,writes,rfl⟩
  obtain ⟨t,mv,eq⟩ := cert.placed (n := 3) rfl rfl (by decide) rfl live site
  exact ⟨t,mv,by simp [eq,copyOps,evalBlock,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,out],
    by simp [eq,copyOps,evalBlock,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,count]⟩

theorem region {u : Memory} (tab : Edge.TableAt u p X) (fits : Edge.FitsTable w X) :
    Edge.RegionFits u p (m*n) w := by
  intro j hj
  let i : Fin (m*n) := ⟨j,hj⟩
  rw [Edge.tableAt_iff_flat.mp tab i]
  exact fits i.divNat i.modNat

/-- Uniform even on repetitions of syntactically valid, incorrect answers. -/
theorem reply {x : SVPBoost.Reply n} (pos : 0 < n)
    (ok : xs ∈ (SVPBoost.tapes S Q T k).support) (hx : x ∈ xs) (j : Fin n) :
    bits (x.getD 0 j) ≤ (svpBits Q).length ^ 2 := by
  cases x with
  | none => exact Nat.zero_le _
  | some z =>
    have b := SVPBoost.coordinate_width (SVPBoost.tape_widths pos ok hx) j
    change bits (z j) ≤ _
    omega

def width (w L : ℕ) := 1 + w + Nat.pow L 2

theorem fits (h : ShortestRAM.Input p q a buf X xs s.mem) (pos : 0 < n)
    (small : Edge.FitsTable w X) (ok : xs ∈ (SVPBoost.tapes S Q T k).support) :
    ShortestRAM.measured s.mem p q a m n xs.length ≤ width w (svpBits Q).length := by
  apply ShortestRAM.measured_le.mpr
  refine ⟨by unfold width; omega,region h.matrix (fun i j => (small i j).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..))),?_,?_⟩
  · intro j hj
    rw [h.target ⟨j,hj⟩]
    exact Nat.zero_le _
  · have rows : Edge.TableAt s.mem (a+n*n) (fun i : Fin xs.length => (xs.get i).getD 0) :=
      h.replies
    exact region rows fun i j => (reply pos ok (List.get_mem _ i) j).trans (Nat.le_add_left ..)

#print axioms transfer
#print axioms adapter
#print axioms fits
end CVPRelease.BatchPick
