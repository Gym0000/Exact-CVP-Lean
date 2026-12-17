import ExactCVP.ReleaseLeafBatchCost

/-! Prefix properties of a stopped path, including the random writer. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open LinftySVP.Algorithm (Instr run_one step_const constState step_deterministic)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget step_outside)

/-- A segment with a sample-dependent end cannot use one global
WritePrefix at the longest fuel. This relation follows the realized
transitions and checks every individual store up to the stopping time. -/
inductive Route (P : Program) (lo hi : ℕ) (E : Finset ℕ) : State → State → ℕ → Prop where
  | nil {s : State} (live : s.halted = false) : Route P lo hi E s s 0
  | cons {s y z : State} {n : ℕ}
      (live : s.halted = false) (inside : lo ≤ s.pc ∧ s.pc < hi)
      (writes : ∀ op, P[s.pc]? = some op → ∀ l, writeTarget s.mem op = some l → l ∈ E)
      (move : y ∈ (LinftySVP.Algorithm.step P s).support)
      (tail : Route P lo hi E y z n) : Route P lo hi E s z (n+1)

namespace Route
variable {lo hi lo' hi' n k : ℕ} {E F : Finset ℕ} {y : State}

theorem live (h : Route P lo hi E s z n) : s.halted = false := by
  cases h <;> assumption

theorem seq (a : Route P lo hi E s y n) (b : Route P lo hi E y z k) :
    Route P lo hi E s z (n+k) := by
  induction a with
  | nil => rwa [zero_add]
  | cons on inside wr move _ ih =>
    rw [Nat.succ_add]
    exact .cons on inside wr move (ih b)

theorem mono (a : Route P lo hi E s z n) (below : lo' ≤ lo) (above : hi ≤ hi')
    (sub : E ⊆ F) : Route P lo' hi' F s z n := by
  induction a with
  | nil on => exact .nil on
  | cons on inside wr move _ ih =>
    exact .cons on ⟨below.trans inside.1,inside.2.trans_le above⟩
      (fun op fetch l hit => sub (wr op fetch l hit)) move ih

theorem of_run (hz : z ∈ (run P n s).support) (on : z.halted = false)
    (wr : WritePrefix P s n E)
    (bounds : ∀ j < n, ∀ w ∈ (run P j s).support, lo ≤ w.pc ∧ w.pc < hi) :
    Route P lo hi E s z n := by
  induction n generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact .nil on
  | succ n ih =>
    have live : s.halted = false := by
      by_contra! h
      rw [LinftySVP.Algorithm.run_halted P _ s (by cases h' : s.halted <;> simp_all)] at hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      contradiction
    obtain ⟨y,step,rest⟩ := (PMF.mem_support_bind_iff ..).mp hz
    have start : s ∈ (run P 0 s).support := (PMF.mem_support_pure_iff ..).mpr rfl
    have more (j : ℕ) (u : State) (hu : u ∈ (run P j y).support) :
        u ∈ (run P (j+1) s).support := (PMF.mem_support_bind_iff ..).mpr ⟨y,step,hu⟩
    exact .cons live (bounds 0 (Nat.succ_pos _) _ start)
      (wr 0 (Nat.succ_pos _) _ start live) step (ih rest
        (fun j hj w hw => wr (j+1) (by omega) w (more j w hw))
        (fun j hj w hw => bounds (j+1) (by omega) w (more j w hw)))

theorem returning {W : Window} {t : Text} (a : PickRow.Return W t s z n E)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    Route P s.pc z.pc E s z n := by
  have span := a.placed P code _ le_rfl
  have short := a.placed _ (EndLeaf.short_at _ _) _ le_rfl
  have loc := EndLeaf.local_control (count := n) code
    (fun _ h _ mem => MatVec.live_prefix short.run a.live h mem)
  apply of_run (by rw [span.run,PMF.mem_support_pure_iff]) a.live (a.written P s rfl a.start code)
  intro j hj w hw
  obtain ⟨lower,upper,_⟩ := loc.2 j hj w hw
  rw [LinftySVP.Algorithm.Structured.fragment_length] at upper
  rw [a.pc]
  exact ⟨lower,upper⟩

theorem charged {W : Window} {t : Text} {ticks time : ℕ}
    (a : PickRow.Charged W P t s z n ticks time E) :
    Route P s.pc z.pc E s z n := returning a.toReturn a.atPC

theorem jump {r dst : ℕ} (on : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r dst)) (ret : run P 1 s = PMF.pure z)
    (live : z.halted = false) (inside : lo ≤ s.pc ∧ s.pc < hi) :
    Route P lo hi E s z 1 := by
  refine .cons on inside ?_ ?_ (.nil live)
  · intro op hit l wr
    obtain rfl := Option.some.inj (hit.symm.trans fetch)
    cases wr
  · rw [← run_one,ret,PMF.mem_support_pure_iff]

theorem back_edge {dst : ℕ} (on : s.halted = false)
    (code : At P s.pc [.const ctl 1,.jmpPos ctl dst])
    (low : lo ≤ s.pc) (high : s.pc+1 < hi) (ctrl : ctl ∈ E) :
    Route P lo hi E s (transfer ctl dst s) 2 := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have last : P[(constState s ctl 1).pc]? = some (.jmpPos ctl dst) := by
    change P[s.pc+1]? = _
    simpa using code 1 (by simp)
  have path : run P 1 (constState s ctl 1) = PMF.pure (transfer ctl dst s) := by
    rw [run_one]
    exact step_deterministic P _ _ rfl last (by simp) (by simp)
  refine .cons on ⟨low,by omega⟩ ?_ ?_ (jump rfl last path rfl ⟨?_,high⟩)
  · intro op hit l wr
    obtain rfl := Option.some.inj (hit.symm.trans first)
    exact (Option.some.inj wr) ▸ ctrl
  · rw [step_const P s ctl 1 on first,PMF.mem_support_pure_iff]
  · exact low.trans (Nat.le_succ _)

end Route

#print axioms Route.of_run
#print axioms Route.returning
#print axioms Route.back_edge

end CVPRelease.LeafBatch
