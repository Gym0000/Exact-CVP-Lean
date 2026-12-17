import ExactCVP.ReleaseWalkStateResult
import ExactCVP.ReleaseWalkStateRequest

/-!
# Reduction of adaptive connectors to local flat specifications

The caller supplies its program, write allowance, budgets and site
invariants. All path and cost obligations below use the original physical
`Entry`, `Move` and `Repeat.End` contracts. No tree is an argument to a
local hardware obligation.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Program WellFormed)
open CVPRelease.Flow (Exit)
open Adaptive (Budget Charge Move Entry)

abbrev Machine := LinftySVP.Algorithm.State

/-- Extra site invariants may record PCs, buffer layout and any caller
data carried across nodes. The cursor itself has the fixed ABI. -/
structure Site where
  program : Program
  writes : Finset ℕ
  budget : Budget
  base : ℕ
  dst : ℕ
  atNode : ℕ → State → Machine → Prop
  atReturn : Machine → Prop

variable {N P h k r : ℕ} {hN : 0 < N} {x : Block N}
  {L : Site} {Z : Program} {T : ℕ → ℕ} {s : State} {z : Machine}

/-- Contents required on reaching a node, including a terminal one. -/
structure Loaded (L : Site) (x : Block N) (P h r : ℕ) (s : State) (z : Machine) : Prop where
  params : Fixed z.mem N P L.base L.dst h r
  cursor : s.At h P z.mem
  encoded : BlockABI.Encoded z.mem L.base x
  site : L.atNode r s z

/-- The local assumptions available to a connector implementation. -/
structure Here (L : Site) (x : Block N) (P h r : ℕ) (s : State) (z : Machine) : Prop
    extends Loaded L x P h r s z where
  live : z.halted = false
  well : WellFormed z
  bound : r < P^10 * 2^(h+3)
  valid : State.Valid h s

/-- Use the same physical host for every multiplier, level and reply. -/
def Site.host (L : Site) (hN : 0 < N) (x : Block N) (P h : ℕ) :
    Adaptive.Host P (Option (Coord N)) where
  program := L.program
  writes := L.writes
  budget := L.budget
  node t z := ∃ r s, r < P^10 * 2^(h+3) ∧ Loaded L x P h r s z ∧ Rep hN x h r s t
  result out z := L.atReturn z ∧ BlockABI.Result z.mem out
  read := BlockABI.observe N

theorem ready_iff {t : Plan N P} :
    Adaptive.Ready (L.host hN x P h) t z ↔
      ∃ r s, Here L x P h r s z ∧ Rep hN x h r s t := by
  constructor
  · rintro ⟨live, wf, r, s, bound, loaded, rep⟩
    exact ⟨r, s, ⟨loaded, live, wf, bound, rep.valid⟩, rep⟩
  · rintro ⟨r, s, here, rep⟩
    exact ⟨here.live, here.well, r, s, here.bound, here.toLoaded, rep⟩

/-- Local hardware specification. Entry builds the query at the cursor
and preserves the fixed and varying words through dispatch to the vote.
The leave connector implements the memory-only `dispatch` function on any
physical return. The leaf connector implements `selected`. -/
structure Local (L : Site) (hN : 0 < N) (x : Block N) (P h : ℕ)
    (Z : Program) (T : ℕ → ℕ) (k : ℕ) : Prop where
  call : ∀ (r : ℕ) (s : State) (z : Machine), Here L x P h r s z → s.phase = .ask →
    BlockABI.Request z.mem N P L.base L.dst (Nat.pow 2 (h+3)) r s.level s.goal (rhs P s.index) →
    let q := requested hN P z.mem
    Walk.Valid q →
    ∃ u F p d, Entry (L.host hN x P h) Z T k q z u F p d ∧
      Fixed u.mem N P L.base L.dst h r ∧ s.At h P u.mem ∧
      ∀ y : Exit Bool, Repeat.End Z F p (Vote.repetitions k) (T P) u (Signed.wire q) y →
        Fixed y.state.mem N P L.base L.dst h r → s.At h P y.state.mem →
        y.state.mem 229 = Verdict.word (reply y.state.mem) →
        ∃ t e, Move L.program L.writes L.budget.leave y.state t e ∧
          Loaded L x P h r (dispatch y.state.mem) t
  leaf : ∀ (r : ℕ) (s : State) (z : Machine), Here L x P h r s z → s.phase ≠ .ask →
    ∃ t d, Move L.program L.writes L.budget.leaf z t d ∧
      L.atReturn t ∧ (selected z.mem).At t.mem

/-- The only remaining proof obligations concern the physical moves.
Identification of the query, continuation and output is discharged here. -/
theorem Local.connectors (impl : Local L hN x P h Z T k) :
    Adaptive.Connectors (L.host hN x P h) Z T k := by
  constructor
  · intro q f z legal ready
    obtain ⟨r, s, here, rep⟩ := ready_iff.mp ready
    obtain ⟨live, rfl, _⟩ := rep.request here.cursor here.params here.encoded
    have req := here.cursor.request here.valid here.params
    obtain ⟨u, F, p, d, entry, fixed, cursor, leave⟩ := impl.call r s z here live req legal
    refine ⟨u, F, p, d, entry, ?_⟩
    intro y back
    obtain ⟨params, atY, bit, next⟩ := rep.returned fixed cursor back
    obtain ⟨t, e, move, loaded⟩ := leave y back params atY (by rw [bit]; exact back.bit)
    exact ⟨t, e, move, r, dispatch y.state.mem, here.bound, loaded, next⟩
  · intro out z ready
    obtain ⟨r, s, here, rep⟩ := ready_iff.mp ready
    obtain ⟨t, d, move, site, words⟩ := impl.leaf r s z here rep.leaf.1
    obtain ⟨result, read⟩ := rep.result here.cursor here.params here.encoded words
    exact ⟨t, d, move, ⟨site, result⟩, read⟩

/-- Exactly the host expected by `Adaptive.execute_signed`. -/
abbrev Site.signed (L : Site) (hN : 0 < N) (A B C : Edge N) : Adaptive.SignedHost A B C :=
  L.host hN (encode A B C) (padSize N (height (encode A B C))) (height (encode A B C))

variable {A B C : Edge N}

/-- Interface for the separate random initializer. No quality assumption
on the particular draw is needed, even for the two extreme values. -/
theorem signed_node (draw : Adaptive.Multiplier (Walk.signedTrial hN A B C).bits)
    (loaded : Loaded L (encode A B C) (padSize N (height (encode A B C)))
      (height (encode A B C)) draw.val (State.initial (height (encode A B C))) z) :
    (L.signed hN A B C).node ((Walk.signedTrial hN A B C).plan draw) z := by
  have bound := draw.isLt.trans_eq (Walk.multiplier_count N (height (encode A B C)))
  exact ⟨draw.val, _, bound, loaded, signed_initial hN A B C draw⟩

theorem signed_connectors
    (impl : Local L hN (encode A B C) (padSize N (height (encode A B C)))
      (height (encode A B C)) Z T (Adaptive.signedK A B C)) :
    Adaptive.Connectors (L.signed hN A B C) Z T (Adaptive.signedK A B C) :=
  impl.connectors

/-- Recover the flat trajectory of any existing adaptive physical path.
Every bit in this statement is the bit read at register 229 of its turn. -/
theorem physical_steps {M : Adaptive.Host P (Option (Coord N))} {t : Plan N P}
    {y : Exit (Adaptive.Record P (Option (Coord N)))}
    (a : Rep hN x h r s t) (path : Adaptive.Path M Z T k t z y) :
    let u := s.follow (y.value.turns.map Adaptive.Turn.bit)
    Steps hN x P h r s (y.value.turns.map Adaptive.Turn.answer) u ∧
      State.Valid h u ∧ u.phase ≠ .ask ∧ y.value.result = verify hN x u.candidate := by
  obtain ⟨u, steps, stop, result⟩ := a.trace_iff.mp path.trace
  have eq := steps.follow
  rw [List.map_map] at eq
  change s.follow (y.value.turns.map Adaptive.Turn.bit) = u at eq
  dsimp only
  rw [eq]
  exact ⟨steps, (steps.account a.valid).1, stop, result⟩

#print axioms ready_iff
#print axioms Local.connectors
#print axioms signed_node
#print axioms signed_connectors
#print axioms physical_steps

end CVPRelease.WalkState
