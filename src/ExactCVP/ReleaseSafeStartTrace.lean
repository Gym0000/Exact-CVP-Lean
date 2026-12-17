import ExactCVP.ReleaseSafeStartCode

/-!
# Physical traces for straight-line blocks and the low-register back edge
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open RSA.RAM.Lib.Build (Trace)

variable {w : Window} {L N k j b : ℕ} {u v : Memory} {P : Program} {s x z : State}
  {t : Text} {ops : Ops}

private theorem access_one {op : Instr} (fetch : P[s.pc]? = some op)
    (ok : Access L N s.mem op) : AtSteps P 1 s (Access L N) := by
  intro i hi y hy _ o ho
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  obtain rfl : y = s := (PMF.mem_support_pure_iff ..).mp hy
  obtain rfl : o = op := Option.some.inj (ho.symm.trans fetch)
  exact ok

private theorem access_join (h : run P k s = PMF.pure x)
    (f : AtSteps P k s (Access L N)) (g : AtSteps P j x (Access L N)) :
    AtSteps P (k+j) s (Access L N) := by
  intro i hi y hy
  by_cases early : i < k
  · exact f i early y hy
  · rw [show i = k + (i-k) by omega, Input.continue_run h] at hy
    exact g (i-k) (by omega) y hy

/-- A subrun of the move. Its write set and effective address checks cover
every intermediate observation, including those in the middle of a round. -/
structure Segment (w : Window) (L N b : ℕ) (P : Program) (s z : State) (k : ℕ) : Prop where
  span : Span w b P s z k
  live : z.halted = false
  writes : WritePrefix P s k (moveWrites L N)
  access : AtSteps P k s (Access L N)

theorem Segment.join (f : Segment w L N b P s x k) (g : Segment w L N b P x z j) :
    Segment w L N b P s z (k+j) :=
  ⟨f.span.join g.span, g.live, writePrefix_append f.span.run f.writes g.writes,
   access_join f.span.run f.access g.access⟩

theorem Segment.frame (h : Segment w L N b P s z k) :
    SameOutside (moveWrites L N) s.mem z.mem :=
  h.writes.frame k le_rfl z (by rw [h.span.run]; simp)

theorem Segment.test {target : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos 11 target)) (addr : target ≤ b) (reg : 11 < w.hi)
    (word : bits (s.mem 11) ≤ (w.env 0).width) :
    Segment w L N b P s (testState 11 target s) 1 :=
  ⟨Steps.testSpan live fetch addr reg word, rfl, Trace.first fetch (by simp [writeTarget]),
    access_one fetch ⟨rfl, trivial⟩⟩

/-- Placement-independent certificates for the two constituent Texts. -/
structure LowTrace (w : Window) (L N : ℕ) (t : Text) (u v : Memory) (k : ℕ) : Prop
    extends Trace w (moveWrites L N) t u v k where
  access : ∀ (P : Program) (s : State), s.mem = u → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → AtSteps P k s (Access L N)

theorem LowTrace.runs (h : LowTrace w L N t u v k) :
    Runs w t u k (moveWrites L N) (fun m => m = v) :=
  ⟨v, k, h.steps, le_rfl, rfl, h.frame, h.writes⟩

theorem LowTrace.placed (h : LowTrace w L N t s.mem v k)
    (live : s.halted = false) (here : At P s.pc (fragment ctl (lowered t) s.pc))
    (room : s.pc + (lowered t).size ≤ b) :
    ∃ z, Segment w L N b P s z k ∧ z.pc = s.pc + (lowered t).size ∧ z.mem = v := by
  obtain ⟨z, mem, pc, running, path⟩ := h.steps s rfl
  exact ⟨z, ⟨path P live here _ room, running live, h.writes P s rfl live here,
    h.access P s rfl live here⟩, pc, mem⟩

def Checked (w : Window) (L N : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: os, m =>
    (∀ d, op.lower bank 0 ≠ .fairBit d) ∧ safeOp w m (op.lower bank 0) ∧
    (op.lower bank 0).writeAddress m ∈ moveWrites L N ∧
    Access L N m (op.lower bank 0).instruction ∧
    Checked w L N os ((op.lower bank 0).eval m false)

theorem checked_trace (ops : Ops) (h : Checked w L N ops u) :
    LowTrace w L N (block ops) u (evalBlock ops u) ops.length := by
  induction ops generalizing u with
  | nil =>
    refine ⟨Trace.skip .., ?_⟩
    intro _ _ _ _ _ i hi
    exact (Nat.not_lt_zero _ hi).elim
  | cons op os ih =>
    obtain ⟨det, safe, dst, ok, more⟩ := h
    have f := Trace.atom op det safe dst
    have g := ih more
    rw [List.length_cons, Nat.add_comm]
    refine ⟨f.seq g.toTrace, ?_⟩
    rintro P s rfl live here
    obtain ⟨y, mem, pc, active, path⟩ := f.steps s rfl
    have fetch : P[s.pc]? = some (op.lower bank 0).instruction := by
      exact here.first 0 Nat.zero_lt_one
    exact access_join (path P live here.first _ le_rfl).run (access_one fetch ok)
      (g.access P y mem (active live) (pc ▸ here.second))

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.Segment.test
#print axioms CVPRelease.SafeStart.checked_trace
#print axioms CVPRelease.SafeStart.LowTrace.runs
