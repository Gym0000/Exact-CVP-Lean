import ExactCVP.ReleaseMoveOneCompare

/-! # A recoverable frontier on both local and issued exits -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State)
open RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Plan)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {plan : Plan m n} {ν : PMF (Exit (Coeff n))}
  {τ : Cost} {j : Exit (Coeff n)} {y : Exit (NetTape.Tape n h)}

/-- Local returns have no wire and the old clean bank has a zero header. -/
def wireLength : Plan m n → ℕ
  | .padding | .rejected => 0
  | .ask c => IssuedClip.length c

/-- This expression uses two reads of actual memory. It reserves two empty
headers even on a local path, so a caller can compute it without a branch. -/
def cursor (a : Memory) :=
  let d := (a 204).toNat
  Issued.frontier d (a d).toNat

structure Reusable (P b o m n h u : ℕ) (e : ℤ) (a : Memory) : Prop where
  reserved : IssuedClip.Reserved m b (z P n h) u o e a
  height : a 246 = (h : ℤ)
  rank : a 210 = (n : ℤ)
  bank : a 204 = (p P m n h : ℤ)

theorem Bridge.reusable (f : Bridge H S s P b o u e X A y v)
    (d : Dispatch H S v P b o u h e X A τ plan ν) (hj : j ∈ ν.support) :
    Reusable P b o m n h u e j.state.mem ∧
      j.state.mem (p P m n h) = (wireLength plan : ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,saved,_,_,clean⟩ := d.delivered.valid _ hj
  have ports := f.ready.ports
  have reserve := ports.reserved
  have keep : IssuedClip.Reserved m b (z P n h) u o e j.state.mem :=
    ⟨(saved 240 (by decide) (by decide)).trans reserve.rows,
     (saved 241 (by decide) (by decide)).trans reserve.matrix,
     (saved 242 (by decide) (by decide)).trans reserve.target,
     (saved 243 (by decide) (by decide)).trans reserve.scale,
     (saved 244 (by decide) (by decide)).trans reserve.exponent,
     (saved 245 (by decide) (by decide)).trans reserve.output⟩
  have height := (saved 246 (by decide) (by decide)).trans ports.height
  have lay := f.ready.arena.layout h
  have := lay.outputHigh
  have branch := d.branch
  cases plan with
  | padding | rejected =>
    have sk := (Local.result branch hj).1
    have rank := (f.paid.frame 210 (by decide)).trans f.draw.stored.1.rank
    refine ⟨⟨keep,height,(sk.frame 210 ?_).trans rank,(sk.frame 204 ?_).trans ports.bank⟩,?_⟩
    · rw [IssuedClip.mem_local]; omega
    · rw [IssuedClip.mem_local]; omega
    · exact (clean _ le_rfl).trans (Nat.cast_zero.symm)
  | ask c =>
    obtain ⟨a,μ,ξ,_,mem,_,g,rfl⟩ := (show Called .. from branch)
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    have ptr : a.mem 204 = (p P m n h : ℤ) := mem.symm ▸ ports.bank
    refine ⟨⟨keep,height,(g.result ht).1.finished.sources.rows,(g.frame ht 204 ?_).trans ptr⟩,
      (g.encoded (v := t) ht).source.header⟩
    have := lay.zeroHigh
    have := lay.fieldHigh
    have := lay.toLayout.high
    rw [IssuedClip.changes,Finset.mem_union,Issued.mem_writes,QueryRAM.wire_mem,
      Issued.mem_changes,IssuedClip.mem_writes,Issued.dst,Issued.out]
    omega

theorem Run.reusable (g : Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    Reusable P b o m n h u e j.state.mem ∧
    j.state.mem (p P m n h) = (wireLength (request P h A j.state) : ℤ) := by
  obtain ⟨y,v,ξ,t,f,d,ht,rfl⟩ := g.path hj
  have obs : sample P n h t.state = y.value := f.observe d ht
  change Reusable _ _ _ _ _ _ _ _ t.state.mem ∧
    t.state.mem _ = (wireLength (request P h A t.state) : ℤ)
  rw [request,obs]
  exact f.reusable d ht

theorem Run.cursor (g : Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    P < MoveOne.cursor j.state.mem ∧ MoveOne.cursor j.state.mem ≤ P + increment h A ∧
    Guest.Clean (MoveOne.cursor j.state.mem) j.state.mem := by
  obtain ⟨w,header⟩ := g.reusable hj
  have clean := (g.result hj).clean
  have small := next_le P A g.full (sample P n h j.state)
  change IssuedClip.nextBank _ (request P h A j.state) ≤ _ at small
  rw [MoveOne.cursor,w.bank,Int.toNat_natCast,header,Int.toNat_natCast,← limit_eq]
  have lt : P < p P m n h := by
    obtain ⟨_,_,_,_⟩ := order P m n h
    unfold QueryRAM.count at *
    omega
  have ge (l : ℕ) : p P m n h ≤ Issued.frontier (p P m n h) l :=
    (IssuedClip.before_table ..).trans (Nat.le_add_right ..)
  refine ⟨lt.trans_le (ge _),?_⟩
  cases eq : request P h A j.state with
  | padding | rejected =>
    rw [eq] at clean
    exact ⟨Issued.frontier_mono (Nat.zero_le _),fun i hi => clean i ((ge _).trans hi)⟩
  | ask => rw [eq] at clean small; exact ⟨small,clean⟩

end CVPRelease.MoveOne
