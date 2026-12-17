import ExactCVP.ReleaseNextTurnCurrent

/-! # Exact transfer order and physical bounds, including the loaded words -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)
open Chunks (Access Follows indirect)
open LinftySVP.Algorithm (instructionCost)

variable {P : Program} {s t : State} {e : Exits} {m : Memory}
  {a : Action} {d k F x : ℕ} {q : Grid.Width}

def triple (d : ℕ) (r : Request) : List Access :=
  [.read d r.kind, .read (d+1) r.x, .read (d+2) r.y]

def words (x : ℕ) (q : Grid.Width) : List Access := [.read x q.1, .read (x+1) q.2]

/-- All transfers, in order and with multiplicities, including zero-valued words. -/
def Action.loads (d : ℕ) : Action → List Access
  | .done => []
  | .pick .. => triple d fallback
  | .direct x q => triple d ⟨1,x,0⟩ ++ words x q
  | .hot x y u q _ => triple d ⟨2,x,y⟩ ++ words y q ++ words x u

theorem Action.transfers (a : Action) (d : ℕ) :
    (a.trace d).filterMap id = a.loads d := by cases a <;> rfl

theorem Row.below (row : Row m x q) (clean : Guest.Clean F m) : x+1 < F := by
  by_contra! lo
  have := (row.data.2.symm.trans (clean _ lo))
  have := row.pos.2
  omega

/-- All source addresses, including direct register operands. The
upper bound on the descriptor region holds with equality at the initial
frontier supplied by the materializer. -/
theorem Input.read_bound (h : Input m d k a) (hf : 258 ≤ F) (endp : d+3*k ≤ F)
    (clean : Guest.Clean F m) : ∀ i ∈ a.reads d, i < F := by
  intro i hi
  cases h with
  | done =>
    simp [Action.reads] at hi
    omega
  | pick =>
    simp [Action.reads,fetchReads,pickReads] at hi
    omega
  | direct _ row =>
    have := row.below clean
    simp [Action.reads,selectReads,fetchReads,directReads] at hi
    omega
  | hot _ first second _ =>
    have := first.below clean
    have := second.below clean
    simp [Action.reads,selectReads,fetchReads,hotReads] at hi
    omega

def InRange (m : Memory) (F : ℕ) : Access → Prop
  | .read i w => 257 ≤ i ∧ i < F ∧ m i = w
  | .write .. => False

theorem Head.range {r : Request} (h : Head d k r m) (endp : d+3*(k+1) ≤ F) :
    ∀ z ∈ triple d r, InRange m F z := by
  have := h.high
  simp [triple,InRange,h.tag,h.left,h.right]
  omega

theorem Row.range (h : Row m x q) (clean : Guest.Clean F m) :
    ∀ z ∈ words x q, InRange m F z := by
  have := h.high
  have := h.below clean
  simp [words,InRange,h.data.1,h.data.2]
  omega

theorem Input.load_bound (h : Input m d k a) (endp : d+3*k ≤ F) (clean : Guest.Clean F m) :
    ∀ z ∈ a.loads d, InRange m F z := by
  cases h with
  | done => simp [Action.loads]
  | pick head => exact head.range endp
  | direct head row =>
    rw [Action.loads,List.forall_mem_append]
    exact ⟨head.range endp,row.range clean⟩
  | hot head first second =>
    rw [Action.loads,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨head.range endp,second.range clean⟩,first.range clean⟩

namespace Result

variable (path : Result P e s t d k a)
include path

theorem priced :
    let B := a.width s.pc e d k
    AtSteps P a.ticks s (fun m i => FitsPrice (B+10) (B+12) m i ∧ instructionCost m i ≤ rate B) := by
  intro B j hj v hv live op hit
  have fit := path.path.priced j (hj.trans_eq (a.length d).symm) v hv live op hit
  exact ⟨fit,cost_le_price fit⟩

/-- A statement about the actual fetched host instruction at every tick,
excluding indirect stores and reads of caller scratch or null pointers. -/
theorem access_bound (h : Input s.mem d k a) (hf : 258 ≤ F) (endp : d+3*k ≤ F)
    (clean : Guest.Clean F s.mem) :
    AtSteps P a.ticks s (fun m i => (∀ j ∈ TapeRAM.sources m i, j < F) ∧
      ∀ z, indirect m (some i) = some z → InRange s.mem F z) := by
  intro j hj v hv live op hit
  refine ⟨fun i hi => h.read_bound hf endp clean _ (path.access.1 j hj v hv live op hit i hi),?_⟩
  intro z hz
  have le := hj.trans_eq (a.length d).symm
  have obs := path.path.follows j le v hv
  rw [hit,hz] at obs
  apply h.load_bound endp clean
  rw [← a.transfers]
  exact List.mem_filterMap.mpr ⟨_,List.getElem_mem le,obs.symm⟩

theorem peak {v : State} {j : ℕ} (well : LinftySVP.Algorithm.WellFormed s)
    (le : j ≤ a.ticks) (hv : v ∈ (run P j s).support) :
    LinftySVP.Algorithm.WellFormed v ∧ v.peak ≤ s.peak + 2 * a.fee s.pc e d k := by
  refine ⟨Verdict.run_wellFormed P j well hv,?_⟩
  have bound := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P j _ v well hv
  have := (path.prefix_at le hv).2.2.2
  omega

end Result

#print axioms Action.loads
#print axioms Input.load_bound
#print axioms Result.priced
#print axioms Result.access_bound
#print axioms Result.peak

end CVPRelease.NextTurn
