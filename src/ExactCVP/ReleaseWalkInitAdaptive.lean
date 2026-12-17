import ExactCVP.ReleaseWalkInitLaw

/-! # Feeding the signed adaptive host -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

open WalkState (Site)

variable {N base dst tape p F : ℕ} {s z : State} {L : Site} {A B C : Edge N}
  {ret : Ticket (Walk.multiplierBits N (height (encode A B C))) → State}

/-- The caller's extra node invariant may depend on the entry PC and on
any of the postconditions, including the preserved clean bank. -/
def Accepts (L : Site) (s : State) (x : Block N) (tape p F : ℕ) : Prop :=
  ∀ (r : Ticket (Walk.multiplierBits N (height x))) (z : State),
    Return s z x L.base L.dst tape p F r →
    L.atNode r.val (WalkState.State.initial (height x)) z

theorem accepts_of_post {x : Block N}
    (site : ∀ (r : Ticket (Walk.multiplierBits N (height x))) (z : State),
      z.pc = s.pc + 82 → Post z.mem x L.base L.dst tape p F r →
      L.atNode r.val (WalkState.State.initial (height x)) z) :
    Accepts L s x tape p F :=
  fun r z done => site r z done.pc done.post

theorem Return.loaded {x : Block N} {r : Ticket (Walk.multiplierBits N (height x))}
    (done : Return s z x L.base L.dst tape p F r) (site : Accepts L s x tape p F) :
    WalkState.Loaded L x (padSize N (height x)) (height x) r.val
      (WalkState.State.initial (height x)) z :=
  ⟨done.post.fixed, done.post.cursor, done.post.input.encoded, site r z done⟩

/-- The first represented tree is selected by exactly the packed word.
Its first decision is the request obtained from this physical memory. -/
theorem Return.first_plan (hN : 0 < N)
    {r : Adaptive.Multiplier (Walk.signedTrial hN A B C).bits}
    (done : Return s z (encode A B C) base dst tape p F r) :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    (Walk.signedTrial hN A B C).plan r = .call (WalkState.requested hN P z.mem)
      (fun b => ((WalkState.State.initial h).step b).tree hN x P h r.val) := by
  intro x h P
  rw [(done.post.first hN).2]
  exact (WalkState.signed_first hN A B C r).2

/-- Refine the same physical segment to the adaptive entry contract.
The caller supplies only its own write allowance and node invariant. -/
theorem Run.initial (hN : 0 < N)
    (e : Run L.program s (encode A B C) L.base L.dst tape p F ret)
    (wf : WellFormed s)
    (cover : writes tape N (height (encode A B C)) ⊆ L.writes ∪ Repeat.scratch)
    (site : Accepts L s (encode A B C) tape p F) :
    let h := height (encode A B C)
    Adaptive.Initial (L.signed hN A B C) (Walk.signedTrial hN A B C) s
      (charge N h p F s.pc) (law L.program s N h) := by
  dsimp only
  refine ⟨e.live, wf, e.segment, e.marginal, ?_⟩
  intro y hy
  have done := (e.valid (y := y) hy).2
  exact ⟨done.live, WalkState.signed_node (L := L) (hN := hN)
    (A := A) (B := B) (C := C) y.value (done.loaded site),
    frame_mono done.same cover, done.clock⟩

/-- Direct entry for an existing site. No vote implementation, solver
guarantee, or continuation placement is required. -/
theorem initial (hN : 0 < N) (A B C : Edge N)
    (a : Input s.mem (encode A B C) L.base L.dst tape p F)
    (live : s.halted = false) (wf : WellFormed s)
    (placed : At L.program s.pc (code s.pc))
    (cover : writes tape N (height (encode A B C)) ⊆ L.writes ∪ Repeat.scratch)
    (site : Accepts L s (encode A B C) tape p F) :
    let h := height (encode A B C)
    Adaptive.Initial (L.signed hN A B C) (Walk.signedTrial hN A B C) s
      (charge N h p F s.pc) (law L.program s N h) := by
  obtain ⟨_, e⟩ := execute a live placed
  exact e.initial hN wf cover site

/-- When building a host, reserve the initializer's writes in its finite
allowance. The code, addresses, connector budgets and predicates are unchanged. -/
def reserve (L : Site) (tape N h : ℕ) : Site :=
  { L with writes := writes tape N h ∪ L.writes }

/-- Variant for a site whose original write set only covers later connectors. -/
theorem initial_reserved (hN : 0 < N) (A B C : Edge N)
    (a : Input s.mem (encode A B C) L.base L.dst tape p F)
    (live : s.halted = false) (wf : WellFormed s)
    (placed : At L.program s.pc (code s.pc))
    (site : Accepts L s (encode A B C) tape p F) :
    let h := height (encode A B C)
    Adaptive.Initial ((reserve L tape N h).signed hN A B C) (Walk.signedTrial hN A B C) s
      (charge N h p F s.pc) (law L.program s N h) :=
  initial (L := reserve L tape N (height (encode A B C))) hN A B C a live wf placed
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) site

/-- Consume the initializer with the existing local walk specification.
All later hardware obligations remain precisely the local ones. -/
theorem execute_signed (hN : 0 < N) (A B C : Edge N)
    (a : Input s.mem (encode A B C) L.base L.dst tape p F)
    (live : s.halted = false) (wf : WellFormed s)
    (placed : At L.program s.pc (code s.pc))
    (cover : writes tape N (height (encode A B C)) ⊆ L.writes ∪ Repeat.scratch)
    (site : Accepts L s (encode A B C) tape p F)
    {Z : Program} {T : ℕ → ℕ} (calls : Signed.Calls Z T)
    (impl : WalkState.Local L hN (encode A B C) (padSize N (height (encode A B C)))
      (height (encode A B C)) Z T (Adaptive.signedK A B C)) :
    let h := height (encode A B C)
    ∃ μ, Adaptive.SignedRun Z T hN A B C (L.signed hN A B C) s (charge N h p F s.pc)
      (law L.program s N h) μ :=
  Adaptive.execute_signed calls (WalkState.signed_connectors impl)
    (initial hN A B C a live wf placed cover site)

#print axioms Return.first_plan
#print axioms Run.initial
#print axioms initial
#print axioms initial_reserved
#print axioms execute_signed

end CVPRelease.WalkInit
