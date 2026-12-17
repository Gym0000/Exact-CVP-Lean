import ExactCVP.ReleaseTurnWinnerPaid

/-! # Credited initialization and the two live transfers to SearchFork -/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program State WellFormed bits instructionCost)
open LinftySVP.Algorithm.Structured (At Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)
open Spec (Basis Coeff)
open ScoreRAM (Traced)
open ScoreFold (Row Reply)
open FlagImage (Local)
open GroupWinner (Resident)

variable {m n F G L w p q u R A : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s b : State} {v a : Memory} {P : Program} {x z : Row n} {old : Reply n}
  {y : Coeff n} {U : Tiny.Change n}

/-- The transport metadata may already live below the trial arena. -/
structure ChangeAt (R F u : ℕ) (U : Tiny.Change n) (v : Memory) : Prop where
  high : 258 ≤ u
  finish : u+n*n ≤ F
  rank : v 240 = (n : ℤ)
  len : v 242 = (R : ℤ)
  base : v 245 = (u : ℤ)
  table : Edge.TableAt v u U

theorem ChangeAt.keep (h : ChangeAt R F u U v) (larger : F ≤ G)
    (saved : ∀ i, 240 ≤ i → i ≤ 245 → a i = v i)
    (same : ∀ i, 258 ≤ i → i < F → a i = v i) :
    ChangeAt R G u U a := by
  refine ⟨h.high,h.finish.trans larger,(saved _ (by decide) (by decide)).trans h.rank,
    (saved _ (by decide) (by decide)).trans h.len,
    (saved _ (by decide) (by decide)).trans h.base,?_⟩
  intro i j
  have := Edge.flat_bound i j
  have := h.high
  have := h.finish
  exact (same _ (by omega) (by omega)).trans (h.table i j)

theorem ChangeAt.update (h : ChangeAt R F u U v) (out : Post F w p q B t old z v a) :
    ChangeAt R F u U a :=
  h.keep le_rfl (fun i lo hi => upper out.frame i (by omega) (by omega))
    (fun i lo _ => TurnWinner.high out.frame i (by omega))

def Initialized (v a : Memory) : Prop :=
  SameOutside initWrites v a ∧ a 169 = 0 ∧ a 170 = 0 ∧ a 171 = 0

theorem Initialized.empty (h : Initialized v a) : Invariant F w B t none a :=
  empty_iff.mpr h.2

theorem Initialized.change (h : Initialized v a) (input : ChangeAt R F u U v) :
    ChangeAt R F u U a := by
  apply input.keep le_rfl <;> intro i lo hi <;> apply h.1 <;> rw [initWrites,mem_rg] <;> omega

theorem init_safe (v : Memory) : safeBlock (ScoreRAM.window 265 0 0 0) initOps v := by
  simp [initOps,safeBlock,safeOp,lower,Op.instruction,memoryAddresses,operands,ScoreRAM.window]

theorem init_exact (v : Memory) :
    ∃ a, Traced (ScoreRAM.window 265 0 0 0) initText v a 3 initWrites (List.replicate 3 none) ∧
      Initialized v a := by
  have wr : writesIn initWrites initOps v := by
    simp [initOps,writesIn,lower,Op.writeAddress,initWrites]
  have tr := ExactRun.ofBlock initOps (init_safe v) wr
  refine ⟨_,⟨tr,rfl,Observed.ops _ (by simp [initOps,lower]) rfl⟩,tr.frame,?_⟩
  simp [initOps,evalBlock,lower,Op.eval,Finsupp.update_apply]

theorem init_contract (v : Memory) :
    Runs (ScoreRAM.window 265 0 0 0) initText v 3 initWrites (Initialized v) ∧
    PrefixIn initText v 3 initWrites := by
  obtain ⟨_,tr,out⟩ := init_exact v
  exact ⟨tr.runs out,tr.writes⟩

/-- Three eight-bit destinations, each at cost nine. No caller data is read. -/
theorem prologue (live : s.halted = false) (here : At P s.pc (initCode s.pc)) :
    ∃ b, ScoreFold.Paid 265 (s.pc+3) 0 0 0 P s b 3 3 initWrites (List.replicate 3 none) ∧
      Local P s b 27 ∧ b.time = s.time+27 ∧ Initialized s.mem b.mem := by
  obtain ⟨_,tr,out⟩ := init_exact s.mem
  obtain ⟨b,paid,post⟩ := ScoreFold.pay (post := Initialized s.mem) tr rfl out live here
    (show s.pc+3 ≤ s.pc+3 from le_rfl)
  have clock : b.time = s.time+27 := Clear.block_time (init_safe s.mem) live here paid.run_eq
  exact ⟨b,paid,⟨⟨3,by decide,paid.run_eq⟩,clock.le,paid.live⟩,clock,post⟩

/-- The only two destinations are the transport row and the clean frontier. -/
structure Sent (v a : Memory) : Prop where
  frame : SameOutside finishWrites v a
  row : a 202 = v 170
  frontier : a 204 = v 212

theorem Sent.change (h : Sent v a) (input : ChangeAt R F u U v) :
    ChangeAt R F u U a := by
  apply input.keep le_rfl <;> intro i lo hi <;> apply h.frame <;>
    simp only [finishWrites,Finset.mem_insert,Finset.mem_singleton] <;> omega

theorem Sent.resident (h : Sent v a) (row : Resident F w v x) : Resident F w a x := by
  apply row.keep le_rfl le_rfl
  intro i lo _
  exact h.frame _ (by simp only [finishWrites,Finset.mem_insert,Finset.mem_singleton]; omega)

theorem finish_safe (tag : v 169 = 1) (ptr : v 170 = (p : ℤ)) (frontier : v 212 = (F : ℤ))
    (room : 256 < F) (le : p ≤ F) : safeBlock (ScoreRAM.window F 0 0 0) finishOps v := by
  let W := ScoreRAM.window F 0 0 0
  have one : 1 ≤ (W.env 0).width := ScoreFold.one_fits (W := W) room
  have addr : bits (v 170) ≤ (W.env 0).width := by rw [ptr]; exact address_word le
  have free : bits (v 212) ≤ (W.env 0).width := by rw [frontier]; exact address_word le_rfl
  change safeBlock W finishOps v
  have large : 256 < W.hi := room
  simp [finishOps,safeBlock,safeOp,lower,Op.instruction,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,tag,addr,free]
  omega

theorem finish_exact (inv : Invariant F w B t (some y) v) (frontier : v 212 = (F : ℤ)) :
    ∃ a, Traced (ScoreRAM.window F 0 0 0) finishText v a 2 finishWrites (List.replicate 2 none) ∧
      Sent v a := by
  obtain ⟨r,on,ptr,_,row⟩ := present_iff.mp inv
  have low : 265 ≤ r := row.high
  have fit : r+n ≤ F := row.finish
  have safe := finish_safe on ptr frontier (by omega) (by omega)
  have wr : writesIn finishWrites finishOps v := by
    simp [finishOps,writesIn,lower,Op.writeAddress,finishWrites]
  have tr := ExactRun.ofBlock finishOps safe wr
  refine ⟨_,⟨tr,rfl,Observed.ops _ (by simp [finishOps,lower]) rfl⟩,tr.frame,?_,?_⟩ <;>
    simp [finishOps,evalBlock,lower,Op.eval,Finsupp.update_apply,on]

theorem finish_contract (inv : Invariant F w B t (some y) v) (frontier : v 212 = (F : ℤ)) :
    Runs (ScoreRAM.window F 0 0 0) finishText v 2 finishWrites (Sent v) ∧
    PrefixIn finishText v 2 finishWrites := by
  obtain ⟨_,tr,out⟩ := finish_exact inv frontier
  exact ⟨tr.runs out,tr.writes⟩

theorem finish_charge (on : v 169 = 1) :
    Clear.blockCharge finishOps v = 54 + 2*(bits (v 170) + bits (v 212)) := by
  simp [finishOps,Clear.blockCharge,lower,Op.instruction,Op.eval,instructionCost,
    FasterSVP.RAM.Instr.cost,Finsupp.update_apply,on]
  change 25 + (bits (v 170) + 1)*2 + (25 + (bits (v 212) + 1)*2) = _
  omega

def finishFee (A : ℕ) := 54 + 4*A

/-- The charge depends only on the source and destination pointer widths,
even at a large code address. -/
theorem finish_placed (inv : Invariant F w B t (some y) s.mem)
    (frontier : s.mem 212 = (F : ℤ)) (width : F.size ≤ A)
    (live : s.halted = false) (here : At P s.pc (finishCode s.pc)) :
    ∃ b, ScoreFold.Paid F (s.pc+2) 0 0 0 P s b 2 2 finishWrites (List.replicate 2 none) ∧
      Local P s b (finishFee A) ∧ b.time = s.time+54+2*(bits (s.mem 170)+F.size) ∧
      Sent s.mem b.mem := by
  obtain ⟨_,tr,out⟩ := finish_exact inv frontier
  obtain ⟨b,paid,post⟩ := ScoreFold.pay (post := Sent s.mem) tr rfl out live here
    (show s.pc+2 ≤ s.pc+2 from le_rfl)
  obtain ⟨r,on,ptr,_,row⟩ := present_iff.mp inv
  have low : 265 ≤ r := row.high
  have fit : r+n ≤ F := row.finish
  have safe := finish_safe on ptr frontier (by omega) (by omega)
  have clock := Clear.block_time safe live here paid.run_eq
  rw [finish_charge on,frontier,← Nat.add_assoc] at clock
  change b.time = s.time+54+2*(bits (s.mem 170)+F.size) at clock
  have bound : bits (s.mem 170) ≤ F.size := by
    rw [ptr]; exact Nat.size_le_size (show r ≤ F by omega)
  exact ⟨b,paid,⟨⟨2,by unfold finishFee; omega,paid.run_eq⟩,
    by unfold finishFee; omega,paid.live⟩,clock,post⟩

/-- Discharge the actual common transport interface on a nonempty scan. -/
theorem finish (inv : Invariant F w B t (some y) s.mem) (frontier : s.mem 212 = (F : ℤ))
    (changeData : ChangeAt R F u U s.mem) (width : F.size ≤ A) (well : WellFormed s)
    (live : s.halted = false) (here : At P s.pc (finishCode s.pc)) :
    ∃ b, Local P s b (finishFee A) ∧ b.pc = s.pc+2 ∧ Sent s.mem b.mem ∧
      LinftySVP.Algorithm.run P 2 s = PMF.pure b ∧
      ChangeAt R F u U b.mem ∧ SearchFork.Output R A U y b := by
  obtain ⟨b,paid,mv,_,sent⟩ := finish_placed inv frontier width live here
  have c := sent.change changeData
  obtain ⟨r,_,ptr,_,row⟩ := present_iff.mp inv
  have resident := sent.resident row
  exact ⟨b,mv,paid.next,sent,paid.run_eq,c,mv.live,mv.well well,u,r,F,c.high,
    le_trans (by decide : 258 ≤ 265) resident.high,c.finish,resident.finish,width,
    c.rank,c.len,c.base,sent.row.trans ptr,sent.frontier.trans frontier,c.table,resident.data⟩

#print axioms ChangeAt.keep
#print axioms ChangeAt.update
#print axioms init_contract
#print axioms prologue
#print axioms finish_contract
#print axioms finish_charge
#print axioms finish_placed
#print axioms finish

end CVPRelease.TurnWinner
