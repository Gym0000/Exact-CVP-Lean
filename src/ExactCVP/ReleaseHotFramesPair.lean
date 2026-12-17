import ExactCVP.ReleaseHotFramesHandoff

/-! # Coupling the two actual wrapper executions -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

abbrev Pair (n : ℕ) := Rows n × Rows n

noncomputable def ordered {n : ℕ} (p r : PMF (Rows n)) :=
  p.bind fun xs => r.map (Prod.mk xs)

def total (H w B C : ℕ) := fee left H w B + fee right H w C

theorem total_eq (H w B C : ℕ) : total H w B C = B + C + cost H w 185 := by
  obtain ⟨a,b,c,d⟩ := lengths
  simp only [total, fee, a, b, c, d, cost]
  omega

/-- The state and duration of the first call determine the entry to the second.
Only the list values are projected away from the charged execution. -/
noncomputable def pairs {n : ℕ} (ν : PMF (Exit (Rows n)))
    (next : Exit (Rows n) → PMF (Exit (Rows n))) :=
  Flow.sequence ν fun x => (next x).map fun y => Exit.mk (x.value, y.value) y.state y.ticks

variable {m n F H q w B C : ℕ} {tag : Coeff n} {P : Program} {s a : State} {L R : Slot}
    {p r : PMF (Rows n)} {μ ν : PMF (Exit (Rows n))} {ρ : PMF (Exit (Pair n))}
    {next : Exit (Rows n) → PMF (Exit (Rows n))}

theorem pairs_support {e : Exit (Pair n)} (he : e ∈ (pairs ν next).support) :
    ∃ x ∈ ν.support, ∃ y ∈ (next x).support,
      e = ⟨(x.value,y.value), y.state, x.ticks+y.ticks⟩ := by
  obtain ⟨x, hx, tail⟩ := (PMF.mem_support_bind_iff ..).mp he
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp tail
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  exact ⟨x, hx, y, hy, rfl⟩

structure Done {n : ℕ} (L R : Slot) (s : State) (m F H q : ℕ) (tag : Coeff n)
    (z : Pair n) (v : State) : Prop where
  live : v.halted = false
  pc : v.pc = exitPC L R s.pc
  result : ∃ G, Output m F G H q tag s.mem z.1 z.2 v.mem

/-- A proof of the first wrapper and a family of proofs of the second,
defined only where the first wrapper can actually return. -/
structure Execution {n : ℕ} (L R : Slot) (P : Program) (s : State)
    (m F H q w B C : ℕ) (tag : Coeff n) (p r : PMF (Rows n)) (ρ : PMF (Exit (Pair n))) : Prop where
  stage : Stage P s (total H w B C) (ordered p r) (Done L R s m F H q tag) ρ
  paths : ∃ a μ ν next, Call left L P s F H 8 w B p a μ ν ∧
    (∀ x ∈ ν.support, ∃ b φ, Call right R P x.state (free x.state.mem) H 0 w C r b φ (next x)) ∧
    ρ = pairs ν next

theorem combine (input : Input m F q tag s.mem)
    (l : Call left L P s F H 8 w B p a μ ν)
    (rights : ∀ x ∈ ν.support, ∃ b φ, Call right R P x.state (free x.state.mem) H 0 w C r b φ
      (next x)) :
    Execution L R P s m F H q w B C tag p r (pairs ν next) := by
  refine ⟨⟨?_, ?_, ?_⟩, a, μ, ν, next, l, rights, rfl⟩
  · apply l.stage.segment.seq
    intro x hx
    obtain ⟨_, _, h⟩ := rights x hx
    exact h.stage.segment.map (Prod.mk x.value)
  · rw [pairs, Flow.marginal, ordered, ← l.stage.law, PMF.bind_map]
    apply Flow.bind_on
    intro x hx
    obtain ⟨_, _, h⟩ := rights x hx
    simp only [Function.comp_apply, ← h.stage.law, PMF.map_comp, Function.comp_def]
  · intro e he
    obtain ⟨x, hx, y, hy, rfl⟩ := pairs_support he
    obtain ⟨_, _, h⟩ := rights x hx
    obtain ⟨first, paid⟩ := l.stage.post x hx
    obtain ⟨second, time⟩ := h.stage.post y hy
    refine ⟨⟨second.live, ?_, free x.state.mem, output input first.back second.back⟩,
      (time.trans (Nat.add_le_add_right paid _)).trans_eq (Nat.add_assoc ..)⟩
    exact second.pc.trans ((congrArg (right.nextPC R) first.pc).trans (pcs L R s.pc).2.2.2)

/-- The slot premise can use the actual push certificate and the exact PC.
It has no precondition on the original values of 157, 158 or 159. -/
def LeftSlot {n : ℕ} (L : Slot) (P : Program) (s : State) (m F H q w B : ℕ)
    (tag : Coeff n) (p : PMF (Rows n)) : Prop :=
  ∀ a : State, Paid P left.enter H w (left.putWrites F) s a →
    a.halted = false → a.pc = s.pc+61 → LeftStart m F q tag s.mem a.mem →
    Guest.Placed P a.pc (L a.pc) → ∃ μ, Stage P a B p (Return L a (F+18) H 8) μ

/-- The right guest's law is fixed across all reachable states. Its physical
exit distribution may depend on the complete first execution. -/
def RightSlot {n : ℕ} (L R : Slot) (P : Program) (s : State) (m F H q w B C : ℕ)
    (tag : Coeff n) (p r : PMF (Rows n)) : Prop :=
  ∀ a μ ν, Call left L P s F H 8 w B p a μ ν → ∀ x ∈ ν.support,
    EndAt left L s F H 8 x.value x.state → ∀ b : State,
    Paid P right.enter H w (right.putWrites (free x.state.mem)) x.state b →
    b.halted = false → b.pc = rightPC L s.pc →
    Start right (free x.state.mem) x.state.mem b.mem →
    RightStart m F (free x.state.mem) q tag s.mem x.value b.mem →
    Guest.Placed P b.pc (R b.pc) →
    ∃ φ, Stage P b C r (Return R b (free x.state.mem+8) H 0) φ

theorem first_call (input : Input m F q tag s.mem) (room : F+18 ≤ H)
    (fit : Fits left w s.mem) (wide : addressBits H ≤ w) (live : s.halted = false)
    (here : Guest.Placed P s.pc (left.wrapper L s.pc))
    (body : LeftSlot L P s m F H q w B tag p) :
    ∃ a μ ν, Call left L P s F H 8 w B p a μ ν := by
  refine wrapper_stage left_legal input.entry room fit wide live here ?_
  intro a pre start site
  exact body a pre pre.live (by rw [pre.next, lengths.1]) (left_start input start) site

theorem second_call (input : Input m F q tag s.mem) (pos : 0 < n)
    (fit : Fits left w s.mem) (wide : addressBits H ≤ w)
    (here : Guest.Placed P (left.nextPC L s.pc) (right.wrapper R (left.nextPC L s.pc)))
    (l : Call left L P s F H 8 w B p a μ ν)
    (body : RightSlot L R P s m F H q w B C tag p r)
    (x : Exit (Rows n)) (hx : x ∈ ν.support) :
    ∃ b φ σ, Call right R P x.state (free x.state.mem) H 0 w C r b φ σ := by
  have e := (l.stage.post x hx).1
  rw [← e.pc] at here
  refine wrapper_stage right_legal (e.back.entry input.entry.high) e.back.array.bound
    (e.back.fits pos fit wide) wide e.live here ?_
  intro b pre start site
  have pc : b.pc = rightPC L s.pc :=
    pre.next.trans ((congrArg (right.startPC) e.pc).trans (pcs L R s.pc).2.2.1)
  exact body a μ ν l x hx e b pre pre.live pc start (right_start input e.back start) site

/-- The cap H must cover the first frame. Further room comes from the
actual returned arrays. No deterministic duration is assumed of either LIST. -/
theorem execute (input : Input m F q tag s.mem) (pos : 0 < n) (room : F+18 ≤ H)
    (fit : Fits left w s.mem) (wide : addressBits H ≤ w) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program L R s.pc))
    (first : LeftSlot L P s m F H q w B tag p)
    (second : RightSlot L R P s m F H q w B C tag p r) :
    ∃ ρ, Execution L R P s m F H q w B C tag p r ρ := by
  obtain ⟨one, two⟩ := split here
  obtain ⟨a, μ, ν, l⟩ := first_call input room fit wide live one first
  obtain ⟨next, ok⟩ := Adaptive.select_on ν
    (fun x σ => ∃ b φ, Call right R P x.state (free x.state.mem) H 0 w C r b φ σ) (by
      intro x hx
      obtain ⟨b, φ, σ, path⟩ := second_call input pos fit wide two l second x hx
      exact ⟨σ, b, φ, path⟩)
  exact ⟨_, combine input l ok⟩

#print axioms total
#print axioms total_eq
#print axioms combine
#print axioms first_call
#print axioms second_call
#print axioms execute

end CVPRelease.HotFrames
