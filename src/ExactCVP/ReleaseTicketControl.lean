import ExactCVP.ReleaseTicketTrace

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

namespace Path

variable {w : Window} {E : Finset ℕ} {a b : Text} {m u v : Memory} {k j : ℕ}
    {xs ys : Reads} {r : Fin 256}

theorem positive (on : 0 < m r.val) (room : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (yes : Path w E a m u k xs) :
    Path w E (.ifPos r a b) m u (1+k) xs := by
  refine ⟨Steps.ifTrue on room word yes.steps, ?_⟩
  intro P s hm live placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  change P[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x, testState_pc, hm, on]
  exact (Executed.jump live head).append (test_run live head)
    (yes.trace P x hm rfl (pc ▸ branch))

theorem negative (off : ¬0 < m r.val) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (word : bits (m r.val) ≤ (w.env 0).width) (no : Path w E b m u k xs) :
    Path w E (.ifPos r a b) m (u.update ctl 1) (1+k+2) xs := by
  refine ⟨Steps.ifFalse off room word no.steps, ?_⟩
  intro P s hm live placed
  obtain ⟨head, branch, edge, _⟩ := Returning.if_parts placed
  change P[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have atNo : At P x.pc (fragment ctl (lowered b) x.pc) := pc.symm ▸ branch
  obtain ⟨y, _, ypc, ok, span⟩ := no.steps x hm
  have atBack : At P y.pc [.const ctl 1,
      .jmpPos ctl (s.pc+(lowered b).size+3+(lowered a).size)] := by
    rw [ypc, pc]
    exact edge
  simpa only [List.nil_append, List.append_nil, Nat.add_assoc] using
    (Executed.jump live head).append (test_run live head)
      ((no.trace P x hm rfl atNo).append (span P rfl atNo _ le_rfl).run
        (Executed.back (ok rfl) atBack ctrl))

theorem finish (off : ¬0 < m r.val) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (word : bits (m r.val) ≤ (w.env 0).width) :
    Path w E (.whilePos r a) m (m.update ctl 1) 3 [] := by
  refine ⟨Steps.whileDone off room word, ?_⟩
  intro P s hm live placed
  have loopAt : At P s.pc (fragment ctl (.whilePos r.val (lowered a)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, edge, _, _⟩ := loopAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have exitAt : At P x.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered a).size+5)] :=
    pc.symm ▸ edge
  exact (Executed.jump live head).append (test_run live head)
    (Executed.back (s := x) rfl exitAt ctrl)

theorem more (on : 0 < m r.val) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (word : bits (m r.val) ≤ (w.env 0).width)
    (one : Path w E a m u k xs) (tail : Path w E (.whilePos r a) (u.update ctl 1) v j ys) :
    Path w E (.whilePos r a) m v (1+k+2+j) (xs ++ ys) := by
  refine ⟨Steps.whileMore on room word one.steps tail.steps, ?_⟩
  intro P s hm live placed
  have loopAt : At P s.pc (fragment ctl (.whilePos r.val (lowered a)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, _, branch, edge⟩ := loopAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, hm, on]
  have bodyAt : At P x.pc (fragment ctl (lowered a) x.pc) := pc.symm ▸ branch
  obtain ⟨y, hy, ypc, ok, span⟩ := one.steps x hm
  have atBack : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ypc, pc]
    exact edge
  let z := transfer ctl s.pc y
  have mem : z.mem = u.update ctl 1 := by rw [transfer_mem, hy]
  have ret : z.pc = s.pc := transfer_pc ..
  have atLoop : At P z.pc (fragment ctl (lowered (.whilePos r a)) z.pc) := ret.symm ▸ placed
  simpa only [List.nil_append, Nat.add_assoc] using
    (Executed.jump live head).append (test_run live head)
      ((one.trace P x hm rfl bodyAt).append (span P rfl bodyAt _ le_rfl).run
        ((Executed.back (ok rfl) atBack ctrl).append (run_transfer P ctl s.pc y (ok rfl) atBack)
          (tail.trace P z mem rfl atLoop)))

end Path
end CVPRelease.Ticket
