import ExactCVP.ReleaseRectKeepCharge

/-! # Indirect addresses at the actual ticks of a placed execution -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

open Chunks (Access Follows indirect blockLog)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

variable {os : Ops} {E : Finset ℕ} {k F i : ℕ} {z : State}

theorem no_random (safe : safeBlock W os m) :
    ∀ op ∈ os, ∀ j, op.lower bank 0 ≠ .fairBit j := by
  induction os generalizing m with
  | nil => simp
  | cons op os ih =>
    rw [List.forall_mem_cons]
    exact ⟨safe.1, ih safe.2.2⟩

theorem BlockRun.access (e : BlockRun W os k E H s t)
    {a : Option Access} (log : (blockLog os s.mem)[i]? = some a)
    (seen : z ∈ (run H i s).support) : indirect z.mem H[z.pc]? = a := by
  have site : At H s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [WalkAdvance.block_fixed os s.pc 0]
    exact e.site
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp log
  exact (Chunks.follows_block os (no_random e.checked.safe) e.start site i lt z seen).trans eq

theorem Entry.store_at (e : Entry H p C D R h s t) (lt : i < 66)
    (seen : z ∈ (run H (3*i+2) s).support) :
    indirect z.mem H[z.pc]? = some (.write (p.free+i) (s.mem (134+i))) := by
  have high : 258 ≤ p.free := le_trans (by decide) e.input.space.high
  have base : s.mem ptr.val = (p.free : ℤ) := e.input.ports.free
  have log := Spill.log_at valid high base .save 0 (show i < regs.length by rwa [count])
    (by decide : 2 < 3)
  obtain ⟨lt', _⟩ := List.getElem?_eq_some_iff.mp log
  apply e.path.access _ seen
  rw [enterOps, Spill.log_append, List.getElem?_append_left lt']
  simp only [Nat.add_zero, ite_true, Spill.access, Spill.src, index] at log
  exact log

/-- Tick 1 fetches the actual header word, regardless of all low registers
at return, including the old values of 126 and 214. -/
theorem Restore.header_at (e : Restore H F c m s t)
    (seen : z ∈ (run H 1 s).support) :
    indirect z.mem H[z.pc]? = some (.read 264 (s.mem 264)) := by
  apply e.path.access _ seen
  simp [leaveOps, recover, blockLog, indirect, Named.Op.lower, instr, evalOp,
    Finsupp.update_apply]

theorem Restore.load_at (e : Restore H F c m s t)
    (hi : 265 ≤ F) (header : s.mem 264 = ((F+66 : ℕ) : ℤ)) (cells : Saved F m s.mem)
    (lt : i < 66) (seen : z ∈ (run H (9+(3*i+2)) s).support) :
    indirect z.mem H[z.pc]? = some (.read (F+i) (m (134+i))) := by
  obtain ⟨base, saved⟩ := prep_effect hi header cells
  have log := Spill.log_at valid (by omega : 258 ≤ F) base .restore 0
    (show i < regs.length by rwa [count]) (by decide : 2 < 3)
  simp only [Nat.add_zero, ite_true, Spill.access, Spill.src, saved i lt] at log
  apply e.path.access _ seen
  have len : (blockLog (recover ++ report) s.mem).length = 9 := rfl
  rw [leaveOps, ← List.append_assoc, Spill.log_append, List.getElem?_append_right (by rw [len]; omega),
    len, Nat.add_sub_cancel_left]
  exact log

/-- The supported breakpoint, fetched header and all paired accesses refer
to one and the same trajectory. No global observation clock is assumed. -/
theorem Complete.accesses (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) :
    ∃ t μ x, Entry H p C D R h s t ∧ GuestRun H Z T plan K p C D R h t μ ∧
      x ∈ μ.support ∧ Restore H p.free c s.mem x.state y.state ∧
      y.value = x.value ∧ y.ticks = 200+(x.ticks+207) ∧
      (∀ z ∈ (run H 1 x.state).support,
        indirect z.mem H[z.pc]? = some (.read 264 ((p.free+66 : ℕ) : ℤ))) ∧
      ∀ i < 66,
        (∀ z ∈ (run H (3*i+2) s).support,
          indirect z.mem H[z.pc]? = some (.write (p.free+i) (s.mem (134+i)))) ∧
        (∀ z ∈ (run H (9+(3*i+2)) x.state).support,
          indirect z.mem H[z.pc]? = some (.read (p.free+i) (s.mem (134+i)))) := by
  obtain ⟨t, μ, x, entry, body, hx, last, value, elapsed⟩ := e.route y hy
  have res := body.result x hx
  refine ⟨_, _, _, entry, body, hx, last, value, elapsed, ?_, fun i lt => ⟨?_, ?_⟩⟩
  · intro z hz
    rw [last.header_at hz, res.header.dst]
    rfl
  · exact fun _ hz => entry.store_at lt hz
  · exact fun _ hz => last.load_at entry.input.space.high res.header.dst (entry.retained res) lt hz

#print axioms Entry.store_at
#print axioms Restore.header_at
#print axioms Restore.load_at
#print axioms Complete.accesses

end CVPRelease.RectKeep

