module

public import RSA.RAM.Lib.Compose.Trace

/-! Counted `whilePos` runs with a fixed write set, including both control transfers. -/

public section

namespace RSA.RAM.Lib.Compose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

private theorem writePrefix_jump {P : Program} {s : State} {r target : ℕ} {E : Finset ℕ}
    (h : P[s.pc]? = some (.jmpPos r target)) : WritePrefix P s 1 E := by
  intro j hj u hu _ i fetch a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  have same : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  subst u
  obtain rfl : i = .jmpPos r target := Option.some.inj (fetch.symm.trans h)
  cases hit

private theorem writePrefix_transfer {P : Program} {s : State} {target : ℕ} {E : Finset ℕ}
    (live : s.halted = false) (h : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (ctrl : ctl ∈ E) : WritePrefix P s 2 E := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using h 0 (by simp)
  have second : P[s.pc+1]? = some (.jmpPos ctl target) := by simpa using h 1 (by simp)
  intro j hj u hu _ i fetch a hit
  have clocks : j = 0 ∨ j = 1 := by omega
  rcases clocks with rfl | rfl
  · have same : u = s := (PMF.mem_support_pure_iff _ _).mp hu
    subst u
    obtain rfl : i = .const ctl 1 := Option.some.inj (fetch.symm.trans first)
    exact (Option.some.inj hit) ▸ ctrl
  · rw [run_one, step_const P s ctl 1 live first] at hu
    have same : u = constState s ctl 1 := (PMF.mem_support_pure_iff _ _).mp hu
    subst u
    change P[s.pc+1]? = some i at fetch
    obtain rfl : i = .jmpPos ctl target := Option.some.inj (fetch.symm.trans second)
    cases hit

theorem prefixIn_whileDone {r : Fin 256} {body : Text} {m : Memory} {E : Finset ℕ}
    (off : ¬0 < m r.val) (ctrl : ctl ∈ E) : PrefixIn (.whilePos r body) m 3 E := by
  intro P s hm live placed
  have whileAt : At P s.pc (fragment ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, exitAt, _, _⟩ := whileAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have transferAt : At P x.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered body).size+5)] :=
    pc.symm ▸ exitAt
  exact writePrefix_append (test_run live head) (writePrefix_jump head)
    (writePrefix_transfer (s := x) rfl transferAt ctrl)

theorem prefixIn_whileMore {w : Window} {r : Fin 256} {body : Text}
    {m u : Memory} {k j : ℕ} {E : Finset ℕ}
    (on : 0 < m r.val) (ctrl : ctl ∈ E) (one : Steps w body m u k)
    (writes : PrefixIn body m k E) (rest : PrefixIn (.whilePos r body) (u.update ctl 1) j E) :
    PrefixIn (.whilePos r body) m (1+k+2+j) E := by
  intro P s hm live placed
  have whileAt : At P s.pc (fragment ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head, _, atBody, atBack⟩ := whileAt.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, hm, on]
  have bodyAt : At P x.pc (fragment ctl (lowered body) x.pc) := pc.symm ▸ atBody
  obtain ⟨y, hy, ypc, running, span⟩ := one x hm
  have backAt : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ypc, pc]
    exact atBack
  let back := transfer ctl s.pc y
  have backMem : back.mem = u.update ctl 1 := by rw [transfer_mem, hy]
  have backPC : back.pc = s.pc := transfer_pc ..
  have loopAt : At P back.pc (fragment ctl (lowered (.whilePos r body)) back.pc) :=
    backPC.symm ▸ placed
  simpa only [Nat.add_assoc] using
    writePrefix_append (test_run live head) (writePrefix_jump head)
      (writePrefix_append (span P rfl bodyAt _ le_rfl).run (writes P x hm rfl bodyAt)
        (writePrefix_append (run_transfer P ctl s.pc y (running rfl) backAt)
          (writePrefix_transfer (running rfl) backAt ctrl) (rest P back backMem rfl loopAt)))

/-- The invariant is indexed by the number of remaining positive tests. Each round
takes at most `ticks + 3` steps, and the final failed test and transfer take three.
The round and exit rules receive the memory after the compiler's control write. -/
theorem Runs.whilePos {w : Window} {r : Fin 256} {body : Text} {m : Memory}
    {n ticks : ℕ} {E : Finset ℕ} {I : ℕ → Memory → Prop} {post : Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (init : I n m)
    (test : ∀ j s, I j s → (0 < s r.val ↔ j ≠ 0) ∧ bits (s r.val) ≤ (w.env 0).width)
    (round : ∀ j s, I (j+1) s → Runs w body s ticks E (fun u => I j (u.update ctl 1)))
    (exit : ∀ s, I 0 s → post (s.update ctl 1)) :
    Runs w (.whilePos r body) m (n*(ticks+3)+3) E post := by
  induction n generalizing m with
  | zero =>
    obtain ⟨guard, wide⟩ := test 0 m init
    have off : ¬0 < m r.val := fun h => guard.mp h rfl
    exact ⟨_, 3, Steps.whileDone off room wide, by simp, exit m init,
      (SameOutside.refl E m).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    obtain ⟨guard, wide⟩ := test (j+1) m init
    have on : 0 < m r.val := guard.mpr (Nat.succ_ne_zero j)
    obtain ⟨u, k, path, hk, next, frame, writes⟩ := round j m init
    obtain ⟨v, l, tail, hl, value, lastFrame, lastWrites⟩ := ih next
    refine ⟨v, 1+k+2+l, Steps.whileMore on room wide path tail, ?_, value,
      (frame.update ctrl 1).trans lastFrame, prefixIn_whileMore on ctrl path writes lastWrites⟩
    rw [Nat.succ_mul]
    omega

/-- A countdown register is a common way to discharge the guard and its word width. -/
theorem Runs.countdown {w : Window} {r : Fin 256} {body : Text} {m : Memory}
    {n ticks : ℕ} {E : Finset ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (hi : n ≤ w.hi) (init : I n m)
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (round : ∀ j s, j < n → I (j+1) s → Runs w body s ticks E (I j)) :
    Runs w (.whilePos r body) m (n*(ticks+3)+3) E (I 0) := by
  let J := fun j s => j ≤ n ∧ I j s
  apply Runs.whilePos (I := J) room ctrl ⟨le_rfl, init⟩
  · intro j s h
    rw [counter _ _ h.2]
    exact ⟨by omega, address_word (h.1.trans hi)⟩
  · intro j s h
    exact (round j s (by have := h.1; omega) h.2).result
      (fun u _ hu => ⟨Nat.le_trans (Nat.le_succ j) h.1, stable j u hu⟩)
  · intro s h
    exact stable 0 s h.2

end RSA.RAM.Lib.Compose
