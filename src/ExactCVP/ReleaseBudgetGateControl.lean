import ExactCVP.ReleaseBudgetGateText

/-! Conditional composition with the physical write prefix, including fall-through. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

private theorem jumpWrites {P : Program} {s : State} {r target : ℕ} {E : Finset ℕ}
    (fetch : P[s.pc]? = some (.jmpPos r target)) : WritePrefix P s 1 E := by
  intro j hj u hu _ i hi a ha
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl := Option.some.inj (hi.symm.trans fetch)
  cases ha

private theorem transferWrites {P : Program} {s : State} {target : ℕ} {E : Finset ℕ}
    (live : s.halted = false) (placed : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (ctrl : ctl ∈ E) : WritePrefix P s 2 E := by
  have f : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have g : P[s.pc+1]? = some (.jmpPos ctl target) := by simpa using placed 1 (by simp)
  refine writePrefix_append ((run_one P s).trans (step_const P s ctl 1 live f)) ?_
    (jumpWrites (s := constState s ctl 1) g)
  intro j hj u hu _ i hi a ha
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl := Option.some.inj (hi.symm.trans f)
  exact (Option.some.inj ha) ▸ ctrl

variable {w : Window} {m : Memory} {a b : Text} {r : Fin 256}
    {E : Finset ℕ} {k : ℕ} {post : Memory → Prop}

theorem takeTrue (on : 0 < m r.val) (room : ctl < w.hi)
    (wide : bits (m r.val) ≤ (w.env 0).width) (yes : Runs w a m k E post) :
    Runs w (.ifPos r a b) m (1+k) E post := by
  obtain ⟨u, j, path, le, hu, fr, writes⟩ := yes
  refine ⟨u, 1+j, Steps.ifTrue on room wide path, by omega, hu, fr, ?_⟩
  intro P s hm live placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  change P[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x, testState_pc, hm, on]
  exact writePrefix_append (test_run live head) (jumpWrites head)
    (writes P x hm rfl (pc ▸ branch))

theorem takeFalse (off : ¬0 < m r.val) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (wide : bits (m r.val) ≤ (w.env 0).width)
    (no : Runs w b m k E (fun u => post (u.update ctl 1))) :
    Runs w (.ifPos r a b) m (1+k+2) E post := by
  obtain ⟨u, j, path, le, hu, fr, writes⟩ := no
  refine ⟨_, 1+j+2, Steps.ifFalse off room wide path, by omega, hu, fr.update ctrl 1, ?_⟩
  intro P s hm live placed
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts placed
  change P[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have put : At P x.pc (fragment ctl (lowered b) x.pc) := pc ▸ branch
  obtain ⟨y, _, ypc, running, span⟩ := path x hm
  have code : At P y.pc [.const ctl 1,
      .jmpPos ctl (s.pc+(lowered b).size+3+(lowered a).size)] := by
    rw [ypc, pc]
    exact back
  rw [Nat.add_assoc]
  exact writePrefix_append (test_run live head) (jumpWrites head)
    (writePrefix_append (span P rfl put _ le_rfl).run (writes P x hm rfl put)
      (transferWrites (running rfl) code ctrl))

/-- Increase a fuel bound without changing the witnesses of the execution. -/
theorem pad {t : Text} {j : ℕ} (h : Runs w t m k E post) (bound : k ≤ j) :
    Runs w t m j E post :=
  h.mono (Finset.Subset.refl E) bound (fun _ _ v => v)

theorem putBit {d : Fin 256} {z : ℤ} (room : ctl < w.hi)
    (dest : d.val ∈ E) (small : bits z ≤ 1) (value : post (m.update d.val z)) :
    Runs w (.atom (.const d z)) m 1 E post := by
  have hi : d.val < w.hi := d.isLt.trans room
  have wz : bits z ≤ (w.env 0).width := small.trans (by simp [Window.env])
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [Named.Op.lower, safeOp, Op.instruction, memoryAddresses, operands, hi, wz]
  · simpa [Named.Op.lower, Op.writeAddress]
  · simpa [Named.Op.lower, Op.eval]

/-- Decode signed subtraction directly, even when either natural is zero. -/
theorem nonpos_run {x y : ℕ} (d : Fin 256) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (dest : d.val ∈ E) (diff : m 27 = (x : ℤ) - y)
    (wide : bits ((x : ℤ) - y) ≤ (w.env 0).width) :
    Runs w (nonposBit d) m 4 E (fun u => u d.val = ((decide (x ≤ y)).toNat : ℤ)) := by
  rw [← diff] at wide
  by_cases h : x ≤ y
  · apply takeFalse (k := 1) (r := r[27]) (by change ¬0 < m 27; omega) room ctrl wide
    apply putBit room dest (show bits (1:ℤ) ≤ 1 from le_rfl)
    have ne : d.val ≠ ctl := Nat.ne_of_lt d.isLt
    simp [Finsupp.update_apply, ne, h]
  · apply pad (k := 1+1) _ (by decide)
    apply takeTrue (r := r[27]) (by change 0 < m 27; omega) room wide
    apply putBit room dest (show bits (0:ℤ) ≤ 1 from Nat.zero_le _)
    simp [Finsupp.update_apply, h]

end CVPRelease.BudgetGate
