import ExactCVP.ReleaseColumnRAMCode

/-!
# Exact runs with bounded physical writes

The journal can depend on the actual starting memory. It records every
instruction, including the returning compiler transfers. This makes the
width claim apply even to intermediate values overwritten in the same block.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open DenomRAM (Effect Small Recorded Records effects)
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)

def writeWidth (W : Window) := 2 * (W.env 0).width + 1

structure Trace (W : Window) (t : Text) (v u : Memory) (k : ℕ) (E : Finset ℕ) : Prop
    extends Edge.ExactRun W t v u k E where
  log : ∃ es : List Effect, es.length = k ∧ Recorded t v es ∧
    ∀ e ∈ es, Small (writeWidth W) e

namespace Trace
variable {W : Window} {v u z : Memory} {t b : Text} {j k l : ℕ} {E F : Finset ℕ}

/-- This also checks the data word of each load and store. -/
theorem op_small {o : LinftySVP.Algorithm.Structured.Op} (h : safeOp W v o) :
    bits (o.eval v false (o.writeAddress v)) ≤ writeWidth W := by
  have read := h.2
  unfold writeWidth
  cases o <;> simp [eval, writeAddress, instruction, operands, Finsupp.update_apply] at read ⊢
  case add d a b =>
    have := bits_add_bound _ _ read.1 read.2
    omega
  case sub d a b =>
    have := bits_sub_bound _ _ read.1 read.2
    omega
  case mul d a b =>
    have := bits_mul_bound (v a) (v b)
    omega
  case ediv d a b =>
    have div : bits (v a / v b) ≤ bits (v a) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    omega
  case emod d a b =>
    have := bits_emod_bound (v a) (v b)
    omega
  all_goals first | omega | exact Nat.zero_le _

theorem block_log {ops : Ops} (safe : safeBlock W ops v) :
    (effects ops v).length = ops.length ∧
    (∀ op ∈ ops, ∀ d, op.lower bank 0 ≠ .fairBit d) ∧
    ∀ e ∈ effects ops v, Small (writeWidth W) e := by
  induction ops generalizing v with
  | nil => simp [effects]
  | cons o ops ih =>
    obtain ⟨len, det, rest⟩ := ih safe.2.2
    rw [effects, List.length_cons, List.length_cons, len, List.forall_mem_cons,
      List.forall_mem_cons]
    exact ⟨rfl, ⟨safe.1, det⟩, op_small safe.2.1, rest⟩

theorem ofBlock (ops : Ops) (safe : safeBlock W ops v) (wr : writesIn E ops v) :
    Trace W (block ops) v (evalBlock ops v) ops.length E := by
  obtain ⟨len, det, small⟩ := block_log safe
  exact ⟨Edge.ExactRun.ofBlock ops safe wr, effects ops v, len,
    Recorded.block_ops ops det rfl, small⟩

theorem enlarge (h : Trace W t v u k E) (sub : E ⊆ F) : Trace W t v u k F :=
  ⟨h.toExactRun.enlarge sub, h.log⟩

theorem seq (h : Trace W t v u k E) (g : Trace W b u z l E) :
    Trace W (.seq t b) v z (k+l) E := by
  obtain ⟨es, he, re, se⟩ := h.log
  obtain ⟨fs, hf, rf, sf⟩ := g.log
  exact ⟨h.toExactRun.seq g.toExactRun, es ++ fs, by rw [List.length_append, he, hf],
    re.seq h.toExactRun he rf, List.forall_mem_append.mpr ⟨se,sf⟩⟩

theorem one_small : Small (writeWidth W) (some (256,1)) := by
  change 1 ≤ 2 * (W.env 0).width + 1
  omega

variable {r : Fin 256}

/-- Exit by the actual test and the two-instruction forward transfer. -/
theorem done (off : ¬0 < v r.val) (room : ctl < W.hi)
    (wide : bits (v r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ E) :
    Trace W (.whilePos r b) v (v.update ctl 1) 3 E := by
  refine ⟨⟨Steps.whileDone off room wide, (SameOutside.refl E v).update ctrl 1,
    prefixIn_whileDone off ctrl⟩, [none,some (256,1),none], rfl, ?_, ?_⟩
  · rintro P x rfl live here
    have atLoop : At P x.pc (fragment ctl (.whilePos r.val (lowered b)) x.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using here
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let a := testState r.val (x.pc+3) x
    have pc : a.pc = x.pc+1 := by
      simp [a, LinftySVP.Algorithm.Structured.testState_pc, off]
    have exit : At P a.pc [.const ctl 1, .jmpPos ctl (x.pc+(lowered b).size+5)] :=
      pc.symm ▸ exitAt
    exact (Records.test live head).append (test_run live head) (Records.back rfl exit)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨trivial, one_small, trivial⟩

theorem more (on : 0 < v r.val) (room : ctl < W.hi)
    (wide : bits (v r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ E)
    (body : Trace W b v u j E) (tail : Trace W (.whilePos r b) (u.update ctl 1) z k E) :
    Trace W (.whilePos r b) v z (1+j+2+k) E := by
  obtain ⟨es, len, log, small⟩ := body.log
  obtain ⟨fs, len', later, small'⟩ := tail.log
  refine ⟨⟨Steps.whileMore on room wide body.steps tail.steps,
    (body.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore on ctrl body.steps body.writes tail.writes⟩,
    [none] ++ (es ++ ([some (256,1),none] ++ fs)), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, len, len']
    omega
  · rintro P x rfl live here
    have atLoop : At P x.pc (fragment ctl (.whilePos r.val (lowered b)) x.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using here
    obtain ⟨head, _, atBody, atBack⟩ := atLoop.whileParts
    let a := testState r.val (x.pc+3) x
    have pc : a.pc = x.pc+3 := by
      simp [a, LinftySVP.Algorithm.Structured.testState_pc, on]
    have pos : At P a.pc (fragment ctl (lowered b) a.pc) := pc.symm ▸ atBody
    obtain ⟨y, mem, ypc, runY, hosts⟩ := body.steps a rfl
    have back : At P y.pc [.const ctl 1, .jmpPos ctl x.pc] := by
      rw [ypc, pc]
      exact atBack
    let d := transfer ctl x.pc y
    have dm : d.mem = u.update ctl 1 := by
      rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
    have dp : d.pc = x.pc := transfer_pc ..
    have next := later P d dm rfl (dp.symm ▸ here)
    have backPath := (Records.back (runY rfl) back).append
      (run_transfer P ctl x.pc y (runY rfl) back) next
    have law : run P es.length a = PMF.pure y := by
      rw [len]
      exact (hosts P rfl pos _ le_rfl).run
    exact (Records.test live head).append (test_run live head)
      ((log P a rfl rfl pos).append law backPath)
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨trivial, small, ⟨one_small, trivial⟩, small'⟩

/-- Countdown with no assumption on the incoming control or scratch words. -/
theorem countdown {n : ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n ≤ W.hi)
    (counter : ∀ i a, I i a → a r.val = (i : ℤ))
    (stable : ∀ i a, I i a → I i (a.update ctl 1))
    (step : ∀ i a, i < n → I (i+1) a → ∃ y, Trace W b a y j E ∧ I i y)
    (start : I n v) :
    ∃ z, Trace W (.whilePos r b) v z (n*(j+3)+3) E ∧ I 0 z := by
  suffices loop : ∀ k ≤ n, ∀ a, I k a →
      ∃ y, Trace W (.whilePos r b) a y (k*(j+3)+3) E ∧ I 0 y from loop n le_rfl v start
  intro k
  induction k with
  | zero =>
    intro _ a inv
    have zero : a r.val = 0 := by simpa using counter _ _ inv
    have wide : bits (a r.val) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, done (by omega) room wide ctrl, stable _ _ inv⟩
  | succ k ih =>
    intro hk a inv
    have count := counter _ _ inv
    have on : 0 < a r.val := by omega
    have wide : bits (a r.val) ≤ (W.env 0).width := count ▸ address_word (hk.trans bound)
    obtain ⟨y, body, next⟩ := step k a hk inv
    obtain ⟨out, tail, post⟩ := ih (Nat.le_of_succ_le hk) _ (stable _ y next)
    rw [show (k+1)*(j+3)+3 = 1+j+2+(k*(j+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨out, more on room wide ctrl body tail, post⟩

end Trace

#print axioms Trace.ofBlock
#print axioms Trace.countdown
end CVPRelease.ColumnRAM
