import ExactCVP.ReleaseMoveOneAdapter

/-! # Relocation and physical handoff on every supported random prefix -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State run WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_seq)
open LinftySVP.Layered.Main (Text lowered ctl)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open MoveInit (q)
open CVPRelease.Flow (Exit Segment)

def frontText : Text := .seq MoveInit.fullText adapter

def code (pc : ℕ) (S : Program) : Program :=
  MoveInit.code pc ++ (program (pc+336) ++ IssuedClip.dispatchProgram (pc+355) S)

theorem image_eq (pc : ℕ) (S : Program) :
    code pc S = fragment ctl (lowered frontText) pc ++ IssuedClip.dispatchProgram (pc+355) S := by
  change _ = fragment ctl (.seq (lowered MoveInit.fullText) (lowered adapter)) pc ++ _
  rw [fragment_seq,MoveInit.image_eq,MoveInit.full_size,List.append_assoc]
  rfl

theorem length (pc : ℕ) (S : Program) : (code pc S).length = 821 + 16*S.length := by
  rw [code,List.length_append,List.length_append,MoveInit.length,program_length,
    IssuedClip.dispatch_length]
  omega

theorem embedded (pre S post : Program) :
    At (pre ++ code pre.length S ++ post) pre.length (code pre.length S) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

variable {P b o m n h u pc : ℕ} {a t : Memory} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {y : Exit (NetTape.Tape n h)} {x : NetTape.Tape n h}
  {ρ : ℝ} {μ : PMF (Exit (NetTape.Tape n h))}

theorem parts (site : At H pc (code pc S)) :
    At H pc (MoveInit.code pc) ∧ At H (pc+336) (program (pc+336)) ∧
    At H (pc+355) (IssuedClip.dispatchProgram (pc+355) S) := by
  unfold code at site
  have rest := site.right
  rw [MoveInit.length] at rest
  have tail := rest.right
  rw [program_length] at tail
  exact ⟨site.left,rest.left,tail⟩

theorem untouched (fr : SameOutside writes a t) :
    t 220 = a 220 ∧ t 227 = a 227 ∧ t 222 = a 222 ∧ ∀ i ≥ 257, t i = a i :=
  ⟨fr 220 (by decide),fr 227 (by decide),fr 222 (by decide),
    fun i _ => fr _ (by rw [mem_writes]; omega)⟩

theorem keep_plan {plan : NetTape.Plan m n} {base : ℕ} (hi : 257 ≤ base)
    (fr : SameOutside writes a t) (out : MovePlan.Output A base a plan) :
    MovePlan.Output A base t plan := by
  obtain ⟨act,ask,mul,high⟩ := untouched fr
  cases plan with
  | padding | rejected => exact ⟨act.trans out.1,ask.trans out.2⟩
  | ask c =>
    obtain ⟨on,yes,factor,mat,query⟩ := out
    exact ⟨act.trans on,ask.trans yes,mul.trans factor,
      fun i j => (high (base+i.val*n+j.val) (by omega)).trans (mat i j),query⟩

/-- All input conditions of dispatch, indexed by the tape of the actual first exit. -/
structure Ready (H S : Program) (v : State) (P b o u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) {h : ℕ} (x : NetTape.Tape n h) : Prop where
  arena : Arena P b o m n
  ports : Ports P m n b o h u e v.mem
  planned : MovePlan.Output A (q P n h) v.mem (NetTape.prepare A h x)
  left : Edge.TableAt v.mem b X
  clean : Guest.Clean (p P m n h) v.mem
  live : v.halted = false
  well : WellFormed v
  site : At H v.pc (IssuedClip.dispatchProgram v.pc S)

/-- The return of the fixed adapter remains attached to its own prefix state. -/
structure Bridge (H S : Program) (s : State) (P b o u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) {h : ℕ} (y : Exit (NetTape.Tape n h)) (v : State) : Prop where
  draw : MoveInit.Realized H s P A y
  paid : QueryRAM.Returned (window P m n h u e) H y.state v adapter 19 19 writes
  pc : v.pc = s.pc+355
  time : v.time ≤ y.state.time + fee P m n h u e (s.pc+336)
  ready : Ready H S v P b o u e X A y.value

theorem handoff (entry : Entry P b o u h e X s.mem) (well : WellFormed s)
    (site : At H s.pc (code s.pc S)) (g : MoveInit.DrawRun H s P A h μ) (hy : y ∈ μ.support) :
    ∃ v, Bridge H S s P b o u e X A y v := by
  have f := g.paths y hy
  obtain ⟨pc,alive,out,_⟩ := f.result
  obtain ⟨bank,old⟩ := f.preserved
  obtain ⟨_,atBlock,tail⟩ := parts site
  rw [← pc] at atBlock
  obtain ⟨v,path,ports,next,time⟩ := placed entry.arena f.stored.1
    (entry.caller.keep bank) alive atBlock
  rw [pc] at next time
  have high := (untouched path.frame).2.2.2
  obtain ⟨lo,eq₁,eq₂,eq₃⟩ := order P m n h
  have := entry.arena.high
  refine ⟨v,f,path,next,time,entry.arena,ports,keep_plan (by omega) path.frame out,?_,?_,
    path.live,path.well (g.well well hy).1,by rw [next]; exact tail⟩
  · intro i j
    have := entry.arena.sourceHigh
    have := entry.arena.sourceEnd
    have := Edge.flat_bound i j
    exact (high _ (by omega)).trans ((old _ (by omega) (.inl (by omega))).trans (entry.left i j))
  · intro i hi
    have hz : MoveInit.next P n h ≤ i := show z P n h ≤ i by omega
    exact (high _ (by omega)).trans ((old _ (by omega) (.inr hz)).trans (entry.free _ (by omega)))

theorem Ready.read (w : Ready H S v P b o u e X A x) :
    MoveInit.readPlan A v.mem = NetTape.prepare A h x :=
  MoveInit.readPlan_eq w.ports.matrix w.planned

/-- Direct client of the original dispatch interface. A refinement below also
retains its internal paths for the stronger caller frame. -/
theorem Ready.dispatch (w : Ready H S v P b o u e X A x) (hs : Spec.ExactSVP S ρ)
    (full : LinearIndependent ℚ A.col) (pos : 0 < e) (rep : QueryRAM.Represents X e A) :
    ∃ ν, IssuedClip.Delivered H S v b (q P n h) (p P m n h) o u
      (IssuedClip.dispatchPrice S (Rect.cost hs) A X e h (p P m n h) v.pc o u)
      A (Rect.cost hs) (NetTape.prepare A h x) ν :=
  IssuedClip.dispatch hs full w.planned (w.arena.layout h) w.ports.reserved w.ports.args w.left
    pos rep w.ports.bank w.ports.matrix w.clean w.live w.well w.site

end CVPRelease.MoveOne
