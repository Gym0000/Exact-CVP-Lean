import ExactCVP.ReleaseAuxEntryCode

/-! # Combining local contracts with the library semantics

A Local by itself may hide the tick count. For two certificates at the same
exit, use a host which ends there to identify the live states. This keeps
all the Steps and write witnesses when reusing a Local postcondition.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open PickRow (Return Charged)
open EndLeaf (shortHost short_at)
open LinftySVP.Algorithm (space)

variable {E H : Finset ℕ} {a b : Text} {s u z : State} {P C : Program}
  {B K i j : ℕ} {W V : Window}

/-- Both witnesses are supplied by the RAM proofs, including in the empty case. -/
def Path (a : Text) (s z : State) (E : Finset ℕ) : Prop :=
  ∃ W k, Return W a s z k E

theorem Path.seq (p : Path a s u E) (q : Path b u z H) :
    Path (.seq a b) s z (E ∪ H) := by
  obtain ⟨w,k,h⟩ := p
  obtain ⟨v,j,g⟩ := q
  let r : Window := ⟨258,max w.hi v.hi,max w.width v.width,by decide⟩
  have left : Return r a s u k E := EndLeaf.widen_return (le_max_left ..) (le_max_left ..) h
  have right : Return r b u z j H := EndLeaf.widen_return (le_max_right ..) (le_max_right ..) g
  exact ⟨r,_,left.seq right⟩

theorem Path.live (p : Path a s u E) : u.halted = false := by
  obtain ⟨_,_,r⟩ := p
  exact r.live

theorem Path.pc (p : Path a s u E) : u.pc = s.pc + (lowered a).size := by
  obtain ⟨_,_,r⟩ := p
  exact r.pc

theorem Path.frame (p : Path a s u E) : SameOutside E s.mem u.mem := by
  obtain ⟨_,_,r⟩ := p
  exact r.frame

private theorem before_end (h : run (shortHost s.pc C) i s = PMF.pure u)
    (live : u.halted = false) (other : run (shortHost s.pc C) j s = PMF.pure z)
    (pc : z.pc = s.pc+C.length) : i ≤ j := by
  by_contra! lt
  have loc := EndLeaf.local_control (short_at s.pc C) (count:=i)
    (fun _ hi _ hx => MatVec.live_prefix h live hi hx)
  have := (loc.2 j lt z (by rw [other];simp)).2.1
  omega

/-- A short host is used only to recover the deterministic endpoint.
The path itself works in every host at the original PC. -/
theorem Path.identify (p : Path a s u E)
    (localRun : Local (shortHost s.pc C) s z B)
    (pc : z.pc = s.pc+C.length) (code : GramRAM.code a s.pc = C) : u = z := by
  subst C
  obtain ⟨w,k,r⟩ := p
  have ret := (r.placed _ (short_at s.pc (GramRAM.code a s.pc)) _ le_rfl).run
  obtain ⟨j,_,other⟩ := localRun.run
  have endPC : u.pc = s.pc+(GramRAM.code a s.pc).length := by
    rw [GramRAM.code_length,r.pc]
  have eq := Nat.le_antisymm (before_end ret r.live other pc)
    (before_end other localRun.live ret endPC)
  subst j
  have hu : u ∈ (run (shortHost s.pc (GramRAM.code a s.pc)) k s).support := by
    rw [ret]; simp
  rwa [other,PMF.mem_support_pure_iff] at hu

/-- The sum of physical RAM instruction charges is bounded separately
from the envelope used for Steps. -/
structure Paid (a : Text) (s z : State) (E : Finset ℕ) (B : ℕ) : Prop where
  path : Path a s z E
  time : z.time ≤ s.time+B

theorem Paid.seq (p : Paid a s u E B) (q : Paid b u z H K) :
    Paid (.seq a b) s z (E ∪ H) (B+K) :=
  ⟨p.path.seq q.path,(q.time.trans (Nat.add_le_add_right p.time _)).trans_eq (Nat.add_assoc ..)⟩

theorem Paid.placed (p : Paid a s z E B) (det : coinFree (lowered a) = true)
    (site : At P s.pc (GramRAM.code a s.pc)) :
    ∃ W k, Charged W P a s z k B B E ∧ Local P s z B := by
  obtain ⟨w,k,r⟩ := p.path
  have span := r.placed P site _ le_rfl
  have mem : z ∈ (run P k s).support := by rw [span.run];simp
  have count := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem r.live).trans p.time)
  obtain ⟨q,ops,tr⟩ := WeighAll.trace_of_steps det r.steps r.start site span.run
  have cost := p.time
  have peak : z.peak ≤ max s.peak (space s.mem + 2*B) :=
    (WeighAll.trace_peak tr).trans (by omega)
  exact ⟨w,k,⟨r,site,count,span.run,r.written P s rfl r.start site,span.prefix,
    ⟨q,ops,tr,tr.time⟩,span.time,cost,peak⟩,⟨k,count,span.run⟩,cost,r.live⟩

theorem transfer_path {ls : List Transfers.Link} (h : Transfers.valid ls)
    (live : s.halted = false) :
    ∃ u, Path (block (Transfers.ops ls)) s u (Transfers.touched ls) := by
  obtain ⟨_,p,_⟩ := LayerCache.transfer_exact h s.mem
  obtain ⟨u,_,r⟩ := PickRow.returning live p.steps p.frame p.writes
  exact ⟨u,_,_,r⟩

#print axioms Path.seq
#print axioms Path.identify
#print axioms Paid.placed

end CVPRelease.AuxEntry
