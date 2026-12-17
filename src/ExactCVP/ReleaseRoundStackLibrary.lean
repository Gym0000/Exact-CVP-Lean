import ExactCVP.ReleaseRoundStackCalls

/-! # Physical library certificates for the stack operations at both trial sites -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RoundImage (Core Body Base Begin)
open TurnStack (Paid Pushed Popped pushOps popOps pushWrites popWrites win)
open Spec (Coeff)
open CVPRelease.Flow (Exit)
open TurnTable (Request)

theorem texts (pc : ℕ) :
    fragment ctl (lowered push) pc = pushCode ∧
    fragment ctl (lowered pop) pc = popCode ∧
    (lowered push).size = 119 ∧ (lowered pop).size = 119 :=
  ⟨TurnStack.fixed _ _, TurnStack.fixed _ _,
    (TurnStack.size _).trans ((TurnStack.push_length _).trans steps),
    (TurnStack.size _).trans ((TurnStack.pop_length _).trans steps)⟩

/-- Library and placed observations sharing one physical endpoint. -/
structure Certificate (P : Program) (F w : ℕ) (text : Text) (E : Finset ℕ)
    (s t : State) : Prop where
  library : Runs (win (F+38) w) text s.mem 119 E (fun v => v = t.mem)
  written : PrefixIn text s.mem 119 E
  frame : SameOutside E s.mem t.mem
  path : run P 119 s = PMF.pure t
  pc : t.pc = s.pc+119
  time : t.time ≤ s.time + TurnStack.cost (F+38) w 119
  prefixes : ∀ j ≤ 119, ∀ z ∈ (run P j s).support, SameOutside E s.mem z.mem

variable {P : Program} {os : Ops} {F w : ℕ} {E : Finset ℕ} {s t a : State}

theorem certificate (h : Paid P os (F+38) w E s t) (len : os.length = 119) :
    Certificate P F w (block os) E s t := by
  exact ⟨by rw [← len]; exact h.library, by rw [← len]; exact h.written,
    h.frame, by rw [← len]; exact h.run_eq, by rw [← len]; exact h.next,
    by rw [← len]; exact h.time, by rw [← len]; exact fun _ hj _ hz => h.prefix_frame hj hz⟩

variable {m n : ℕ} {r : Core m n} {body : Body} {inc d k : ℕ}
    {rs : List Request} {x : Option (Coeff n)} {y : Coeff n}
    {law : PMF (Coeff n)} {μ ν : PMF (Exit (Coeff n))}

/-- Uniform runs at entry. The active trial ports are unchanged even if their
old bit widths have no relation to the frame's data width. -/
theorem push_runs (base : Base r) (entry : Begin r rs d F inc x s) :
    Runs (win (F+38) (width r)) push s.mem 119 (pushWrites F bank) (fun u =>
      Pushed F bank s.mem u ∧ TurnStack.Entry (F+38) u ∧
      ∀ i, 152 ≤ i → i ≤ 157 → u i = s.mem i) ∧
    PrefixIn push s.mem 119 (pushWrites F bank) := by
  have input : TurnStack.Entry F s.mem := ⟨base.floor.trans entry.floor, entry.ptr, entry.clean⟩
  obtain ⟨path, written⟩ := TurnStack.push_runs (W := win (F+38) (width r)) valid input
    le_rfl (bank_width base entry)
  exact ⟨path.result (fun _ _ out => ⟨out.1, out.2, fun _ lo hi => raw out.1 lo hi⟩), written⟩

theorem pop_runs {z : State} (base : Base r) (entry : Begin r rs d F inc x s)
    (saved : Pushed F bank s.mem a.mem) (out : Output body a (F+38) (F+inc) r.width y z) :
    Runs (win (F+38) (width r)) pop z.mem 119 (popWrites bank) (fun v =>
      Popped bank s.mem z.mem v ∧ TurnStack.Resumed F bank s.mem y v) ∧
    PrefixIn pop z.mem 119 (popWrites bank) :=
  TurnStack.pop_runs (W := win (F+38) (width r)) valid saved out.returned le_rfl
    (bank_width base entry) (out.bound (Nat.le_of_add_right_le entry.capacity)).2

/-- The suffix certificate begins on the worker's supported exit, even if
the worker used the whole low bank or temporarily wrote its own frame. -/
theorem Trial.library (h : Trial P r body s F inc k law a μ ν) :
    Certificate P F (width r) push (pushWrites F bank) s a ∧
    ∀ e ∈ ν.support, ∃ g ∈ μ.support, e.value = g.value ∧
      e.ticks = 119 + (g.ticks + 119) ∧
      Certificate P F (width r) pop (popWrites bank) g.state e.state := by
  refine ⟨certificate h.first ((TurnStack.push_length _).trans steps), ?_⟩
  intro e he
  obtain ⟨g, hg, val, tick, pay, _⟩ := h.trace e he
  exact ⟨g, hg, val, tick, certificate pay ((TurnStack.pop_length _).trans steps)⟩

/-- Effective addresses of the actual store and load for each bank index. -/
theorem Trial.access (h : Trial P r body s F inc k law a μ ν)
    (e : Exit (Coeff n)) (he : e ∈ ν.support) (i : ℕ) (hi : i < bank.length) :
    (∀ z ∈ (run P (6+(3*i+2)) s).support,
      Chunks.indirect z.mem P[z.pc]? = some (.write (F+1+i) (s.mem bank[i].val))) ∧
    ∃ g ∈ μ.support, e.value = g.value ∧ e.ticks = 119 + (g.ticks + 119) ∧
      ∀ z ∈ (run P (6+(3*i+2)) g.state).support,
        Chunks.indirect z.mem P[z.pc]? = some (.read (F+1+i) (s.mem bank[i].val)) := by
  obtain ⟨g, hg, eq, ticks, pay, _⟩ := h.trace e he
  have frame := h.saved.keep (h.worker.post g hg).1.toProtected
  refine ⟨?_, g, hg, eq, ticks, fun _ hz => TurnStack.pop_load pay frame valid hi hz⟩
  intro z hz
  exact TurnStack.push_store h.first h.entry valid hi hz

#print axioms texts
#print axioms certificate
#print axioms push_runs
#print axioms pop_runs
#print axioms Trial.library
#print axioms Trial.access

end CVPRelease.RoundStack
