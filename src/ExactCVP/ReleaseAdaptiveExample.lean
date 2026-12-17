import ExactCVP.ReleaseAdaptiveConsumer

/-!
# End-to-end use of the adaptive interface

This client starts with the query buffer already present. The decision
loop and both returning branches execute inside the same program. An
arbitrary suffix follows the instruction that clobbers cell 215.
-/

namespace CVPRelease.Adaptive.Consumer

open LinftySVP.Algorithm Guest CVPRelease.Flow

variable {P k F p pc : ℕ} {H Z : Program} {T : ℕ → ℕ} {q : Walk.Query P} {s : State}

def value (b : Bool) : Option Unit := if b then some () else none
def word (a : Option Unit) : ℤ := if a.isSome then 1 else 0
def read (m : Memory) := value (decide (m 215 = 1))
def branch (b : Bool) : Walk.Tree P (Option Unit) := .leaf (value b)
def tree (q : Walk.Query P) : Walk.Tree P (Option Unit) := .call q branch

def budget (Z : Program) (T : ℕ → ℕ) (k F p pc : ℕ) (q : Walk.Query P) : Budget :=
  ⟨⟨0,0⟩, callCharge Z T k F p pc q, dispatchCap (Repeat.endPC pc Z.length), ⟨1,26⟩⟩

/-- Two possible entry points, distinguished by their tree shape.
The leaf expects the countdown to be exhausted, as guaranteed by End. -/
def node (Z : Program) (k F p pc : ℕ) (q : Walk.Query P)
    (t : Walk.Tree P (Option Unit)) (s : State) : Prop :=
  (t = tree q ∧ s.pc = pc ∧ Repeat.Start F p (Vote.repetitions k) s (Signed.wire q)) ∨
  ∃ b, t = branch b ∧ s.pc = Repeat.endPC pc Z.length + 2 ∧
    s.mem 229 = Verdict.word b ∧ s.mem 217 = 0

def host (H Z : Program) (T : ℕ → ℕ) (k F p pc : ℕ) (q : Walk.Query P) :
    Host P (Option Unit) where
  program := H
  writes := {215,229}
  budget := budget Z T k F p pc q
  node := node Z k F p pc q
  result := fun a s => s.pc = Repeat.endPC pc Z.length + 3 ∧ s.mem 215 = word a
  read := read

theorem word_value (b : Bool) : word (value b) = Verdict.word b := by cases b <;> rfl

/-- All three deterministic obligations, independent of any solver law. -/
theorem connectors (pl : Placed H pc (code pc Z)) (T : ℕ → ℕ) (k F p : ℕ) (q : Walk.Query P) :
    Connectors (host H Z T k F p pc q) Z T k := by
  have loc := tail_placed pl
  constructor
  · intro a f s _ ready
    rcases ready.rep with ⟨eq, pos, start⟩ | ⟨b, eq, _⟩
    · obtain ⟨rfl, rfl⟩ := Walk.Tree.call.inj eq
      refine ⟨s, F, p, ⟨0,0⟩, ⟨stay H _ _ ready.live, ?_, start, ?_⟩, ?_⟩
      · rw [pos]
        exact Compile.placed_left (d := tail (Repeat.endPC pc Z.length)) pl
      · rw [pos]
        exact ⟨le_rfl, le_rfl⟩
      · intro y out
        have yp : y.state.pc = Repeat.endPC pc Z.length := by
          rw [out.next, pos, Repeat.nextPC]
        have bit : Verdict.registerBit y = y.value := by
          rw [Verdict.registerBit, out.bit]
          cases y.value <;> rfl
        obtain ⟨t, move, dest, saved, zero⟩ := dispatch loc yp out.live out.bit out.left
        exact ⟨t, _, move, Or.inr ⟨y.value, congrArg branch bit, dest, saved, zero⟩⟩
    · cases eq
  · intro a s ready
    rcases ready.rep with ⟨eq, _⟩ | ⟨b, eq, pos, bit, zero⟩
    · cases eq
    · obtain rfl := Walk.Tree.leaf.inj eq
      obtain ⟨t, move, dest, saved⟩ := save_return loc pos ready.live bit zero
      refine ⟨t, _, move, ⟨dest, saved.trans (word_value b).symm⟩, ?_⟩
      change read t.mem = value b
      rw [read, saved]
      cases b <;> rfl

theorem legal (hq : Walk.Valid q) : (tree q).Legal := by
  rw [tree, Walk.Tree.Legal]
  exact ⟨hq, fun _ => True.intro⟩

theorem eval (K : Walk.Kernel P) (q : Walk.Query P) : (tree q).eval K = (K q).map value := by
  rw [tree, Walk.Tree.eval, PMF.map]
  exact congrArg (PMF.bind _) (funext fun b => by rw [branch, Walk.Tree.eval]; rfl)

/-- At a supported return the bit is already in 215. Running one more
tick would give negative one on either branch. In particular the abort
mass is read before that destructive continuation. -/
theorem one_call (calls : Signed.Calls Z T) (valid : Walk.Valid q)
    (pl : Placed H s.pc (code s.pc Z))
    (st : Repeat.Start F p (Vote.repetitions k) s (Signed.wire q)) :
    let M := host H Z T k F p s.pc q
    ∃ μ : PMF (Exit (Option Unit)), Run M Z T k (tree q) s μ ∧
      μ.map M.output = (Signed.oracle Z T P k q).map value ∧
      μ.toOuterMeasure {x | x.state.mem 215 = 0} = Signed.oracle Z T P k q false ∧
      ∀ x ∈ μ.support, x.state.halted = false ∧ x.state.mem 215 = word x.value ∧
        H[x.state.pc]? = some (.const 215 (-1)) ∧
        ∃ t : State, run H 1 x.state = PMF.pure t ∧ t.mem 215 = -1 := by
  intro M
  have r : Ready M (tree q) s := ⟨st.live, st.well, Or.inl ⟨rfl, rfl, st⟩⟩
  obtain ⟨μ, h⟩ := execute_tree calls (connectors pl T k F p q) (legal valid) r
  refine ⟨μ, h, h.readLaw.trans (eval _ _), ?_, ?_⟩
  · have saved : μ.map (fun x => x.state.mem 215) = (Signed.oracle Z T P k q).map Verdict.word := by
      have eq : μ.map (fun x => x.state.mem 215) = μ.map (word ∘ Exit.value) :=
        Repeat.map_on fun x hx => (h.valid x hx).rep.2
      rw [eq, ← PMF.map_comp, h.marginal, eval, PMF.map_comp]
      exact congrArg (fun f => (Signed.oracle Z T P k q).map f) (funext word_value)
    have mass := congrArg (fun ν : PMF ℤ => ν.toOuterMeasure {0}) saved
    simp only [PMF.toOuterMeasure_map_apply] at mass
    have no : Verdict.word ⁻¹' ({0} : Set ℤ) = {false} := by
      ext b
      change Verdict.word b = 0 ↔ b = false
      cases b <;> decide
    rw [no, PMF.toOuterMeasure_apply_singleton] at mass
    exact mass
  · intro x hx
    have ok := h.valid x hx
    exact ⟨ok.live, ok.rep.2, clobber (tail_placed pl) ok.rep.1 ok.live⟩

/-- At depth zero there is no solver premise. This checks both leaf values,
the exact tick and real charge, and the live continuation in isolation. -/
theorem leaf_only (pl : Placed H pc (tail pc)) (pos : s.pc = pc+2)
    (live : s.halted = false) (b : Bool) (bit : s.mem 229 = Verdict.word b)
    (zero : s.mem 217 = 0) :
    ∃ t : State, run H 1 s = PMF.pure t ∧ t.time = s.time + (25 + b.toNat) ∧
      t.mem 215 = Verdict.word b ∧ t.halted = false ∧
      ∃ u : State, run H 1 t = PMF.pure u ∧ u.mem 215 = -1 := by
  obtain ⟨t, move, dest, saved⟩ := save_return pl pos live bit zero
  exact ⟨t, move.path.run_eq, move.path.time, saved, move.path.live,
    (clobber pl dest move.path.live).2⟩

#print axioms value
#print axioms tree
#print axioms connectors
#print axioms one_call
#print axioms leaf_only

end CVPRelease.Adaptive.Consumer
