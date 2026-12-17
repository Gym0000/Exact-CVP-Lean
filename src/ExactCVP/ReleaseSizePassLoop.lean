import ExactCVP.ReleaseSizePassColumn

/-! # Exact execution with a different backsolve duration in each iteration -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

section Control
variable {r : Fin 256} {b : Text} {E : Finset ℕ}

theorem traced_exit (room : ctl < W.hi) (ctrl : ctl ∈ E) (zero : s r.val = 0) :
    Traced W (.whilePos r b) s (s.update ctl 1) 3 E [none,none,none] := by
  have off : ¬0 < s r.val := by omega
  have small : wordBits (s r.val) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  refine ⟨⟨Steps.whileDone off room small, (SameOutside.refl E s).update ctrl 1,
    prefixIn_whileDone off ctrl⟩, rfl, ?_⟩
  intro P x mem live code
  have placed : At P x.pc (fragment ctl (.whilePos r.val (lowered b)) x.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using code
  obtain ⟨head, exitAt, _, _⟩ := placed.whileParts
  let v := testState r.val (x.pc+3) x
  have pc : v.pc = x.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, off]
  have exitCode : At P v.pc [.const ctl 1, .jmpPos ctl (x.pc+(lowered b).size+5)] :=
    pc.symm ▸ exitAt
  exact (Chunks.Follows.jump head).append (test_run live head)
    (Chunks.Follows.transfer (s := v) rfl exitCode)

/-- Join arbitrary body and tail lengths, including both real jumps
and the compiler control write between them. -/
theorem traced_more {u : Mem} {j : ℕ} {l t : Log} (room : ctl < W.hi) (ctrl : ctl ∈ E)
    (on : 0 < s r.val) (small : wordBits (s r.val) ≤ (W.env 0).width)
    (body : Traced W b s u k E l)
    (tail : Traced W (.whilePos r b) (u.update ctl 1) y j E t) :
    Traced W (.whilePos r b) s y (1+k+2+j) E ([none] ++ (l ++ ([none,none] ++ t))) := by
  refine ⟨⟨Steps.whileMore on room small body.steps tail.steps,
    (body.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore on ctrl body.steps body.writes tail.writes⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, body.length, tail.length]
    omega
  intro P x mem live code
  have placed : At P x.pc (fragment ctl (.whilePos r.val (lowered b)) x.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using code
  obtain ⟨head, _, atBody, atBack⟩ := placed.whileParts
  let v := testState r.val (x.pc+3) x
  have pc : v.pc = x.pc+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
  have inside : At P v.pc (fragment ctl (lowered b) v.pc) := pc.symm ▸ atBody
  obtain ⟨z, zm, zp, running, spans⟩ := body.steps v mem
  have back : At P z.pc [.const ctl 1, .jmpPos ctl x.pc] := by rw [zp, pc]; exact atBack
  let next := transfer ctl x.pc z
  have nx : next.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, zm]
  have np : next.pc = x.pc := transfer_pc ..
  have rest := tail.accesses P next nx rfl (np.symm ▸ code)
  have jump := (Chunks.Follows.transfer (running rfl) back).append
    (run_transfer P ctl x.pc z (running rfl) back) rest
  have middle := body.accesses P v mem rfl inside
  have runBody : execute P l.length v = PMF.pure z := by
    rw [body.length]
    exact (spans P rfl inside _ le_rfl).run
  exact (Chunks.Follows.jump head).append (test_run live head) (middle.append runBody jump)

end Control

def passLog (a d : ℕ) (C : Table n) : Log :=
  initLog ++ loopLog (fun k => columnLog a d C k.rev) n le_rfl

theorem loop_exact (l : Layout W a d n) (fit : FitsTable w C)
    (wide : BackRAM.width n w n ≤ (W.env 0).width)
    (hk : k ≤ n) (h : Inv a d C k s) :
    ∃ y, Traced W (.whilePos 234 columnBody) s y (loopTicks n k) (writes d n)
        (loopLog (fun i => columnLog a d C i.rev) k hk) ∧ Inv a d C 0 y ∧ y ctl = 1 := by
  induction k generalizing s with
  | zero =>
    have off : s 234 = 0 := by simpa using h.count
    exact ⟨_, traced_exit l.room ctrl_mem off, h.control l, by simp⟩
  | succ k ih =>
    have on : 0 < s 234 := by rw [h.count]; omega
    have small : wordBits (s 234) ≤ (W.env 0).width := by
      rw [h.count]
      exact address_word (hk.trans l.bound)
    obtain ⟨x, body, next⟩ := column_exact ⟨k,hk⟩ l h fit wide
    obtain ⟨y, tail, done⟩ := ih (Nat.le_of_succ_le hk) (next.control l)
    have both := traced_more l.room ctrl_mem on small body tail
    have idx : (⟨k,hk⟩ : Fin n).rev.val = n-(k+1) := by simp [Fin.rev]
    rw [idx] at both
    exact ⟨y, both, done⟩

/-- End state and the memory interface for a subsequent integer product. -/
structure Written (a d w : ℕ) (C : Table n) (y : Mem) : Prop where
  input : Input a d C y
  values : TableAt y d (Backsolve.change C)
  bound : ∀ i j : Fin n, wordBits (y (d+i.val*n+j.val)) ≤ Backsolve.limit n w
  scratch : y 214 = ((d+n*n : ℕ) : ℤ)
  front : y 239 = ((d+n*n+n : ℕ) : ℤ)
  count : y 234 = 0
  control : y ctl = 1

theorem pass_exact (l : Layout W a d n) (h : Input a d C s) (fit : FitsTable w C)
    (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W passText s y (passTicks n) (writes d n) (passLog a d C) ∧
      Written a d w C y := by
  obtain ⟨x, init, first⟩ := init_exact l h
  obtain ⟨y, path, done, last⟩ := loop_exact l fit wide le_rfl first
  have vals : TableAt y d (Backsolve.change C) := fun i j => done.built i j j.isLt
  refine ⟨y, init.seq path, done.fixed.input, vals, ?_, done.fixed.scratch, done.fixed.front,
    done.count, last⟩
  intro i j
  rw [vals i j]
  exact change_fit fit i j

theorem pass_run (l : Layout W a d n) (h : Input a d C s) (fit : FitsTable w C)
    (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    Runs W passText s (passTicks n) (writes d n) (Written a d w C) := by
  obtain ⟨_, path, done⟩ := pass_exact l h fit wide
  exact path.runs done

#print axioms traced_more
#print axioms loop_exact
#print axioms pass_exact
#print axioms pass_run

end CVPRelease.SizePass
