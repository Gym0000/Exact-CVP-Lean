import ExactCVP.ReleaseIncumbentPrice

/-! # Repeated physical calls in schedule order

The caller supplies block identifiers and concrete replies. At each site
the next call may have an arbitrary PC, scratch contents and enclosing
program. Only the incumbent needs to pass between calls. The run and
its billed cost are produced here for every such handoff.
-/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

/-- The handoff need not even preserve stale incumbent fields. -/
def Carries (m u : Memory) : Prop :=
  u 141 = m 141 ∧ (m 141 = 1 → ∀ i, 142 ≤ i → i ≤ 145 → u i = m i)

theorem Cached.carry (h : Cached J q m) (pass : Carries m u) : Cached J q u := by
  cases q with
  | none => exact pass.1.trans h
  | some t =>
    obtain ⟨flag,x,y,z,key⟩ := h
    have keep := pass.2 flag
    exact ⟨pass.1.trans flag,(keep 142 (by decide) (by decide)).trans x,
      (keep 143 (by decide) (by decide)).trans y,(keep 144 (by decide) (by decide)).trans z,
      (keep 145 (by decide) (by decide)).trans key⟩

/-- Exact total count for the epilogues and final extraction alone. -/
def totalTicks (J : Split.IntInput a b c d) (ht : 0 < T) :
    List (Reply a b c T) → Option (TripleIndex a b c) → ℕ
  | [], old => extractTicks old
  | e::es, old => ticks J ht e.1 old e.2 + totalTicks J ht es (update (J.search ht) old e)

theorem total_bound (J : Split.IntInput a b c d) (ht : 0 < T) (xs : List (Reply a b c T))
    (q : Option (TripleIndex a b c)) :
    totalTicks J ht xs q ≤ xs.length * (14*d + 45) + 6 := by
  induction xs generalizing q with
  | nil => cases q <;> simp [totalTicks, extractTicks]
  | cons e es ih =>
    have tail := ih (update (J.search ht) q e)
    have head := ticks_le J ht e.1 q e.2
    rw [totalTicks, List.length_cons, Nat.succ_mul]
    omega

/-- A continuation contract for all physical handoffs. Costs in the
postcondition add only the observed changes of machine clocks during
the epilogues and extraction. The intervening work belongs to the caller. -/
def Visits (W : Window) (L : ℕ) (J : Split.IntInput a b c d) (X Y Z : ℕ) :
    List (Reply a b c T) → Memory → (State → ℕ → ℕ → Prop) → Prop
  | [], prev, post =>
    ∀ (H : Program) (s : State), Carries prev s.mem → s.halted = false →
      At H s.pc (extractCode s.pc) → s.pc+6 ≤ L →
      ∃ z k, Return W L H s z 6 k extractWrites ∧ PrefixIn extractText s.mem k extractWrites ∧
        post z k (z.time - s.time)
  | e::es, prev, post =>
    ∀ (H : Program) (s : State), Carries prev s.mem → Args d X Y Z e.1 s.mem →
      Rows J X Y Z s.mem → BlockABI.Result s.mem e.2 → s.halted = false →
      At H s.pc (code s.pc) → s.pc+75 ≤ L →
      ∃ z k, Return W L H s z 75 k writes ∧ PrefixIn text s.mem k writes ∧
        Visits W L J X Y Z es z.mem (fun y n cost => post y (k+n) (z.time-s.time+cost))

theorem Return.enlarge {len k : ℕ} {E F : Finset ℕ} (ret : Return W L H s t len k E)
    (sub : E ⊆ F) : Return W L H s t len k F :=
  ⟨ret.pc,ret.live,ret.span,writePrefix_mono ret.writes sub,
    fun j hj v hv => (ret.frame j hj v hv).mono sub⟩

theorem visits (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (xs : List (Reply a b c T)) (old : Cached J q m)
    (post : State → ℕ → ℕ → Prop)
    (finish : ∀ z k cost, Extracted J (xs.foldl (update (J.search ht)) q) z.mem →
      k = totalTicks J ht xs q → cost ≤ W.unit L * k → post z k cost) :
    Visits W L J X Y Z xs m post := by
  induction xs generalizing q m post with
  | nil =>
    intro H s pass live here limit
    obtain ⟨z,ret,pre,_,out,_⟩ := extract_placed lay.room (old.carry pass) live here limit
    exact ⟨z,_,ret,pre,finish z _ _ out rfl (Nat.sub_le_iff_le_add'.mpr ret.span.time)⟩
  | cons e es ih =>
    intro H s pass args rows result live here limit
    have input : Input J X Y Z e.1 q e.2 s.mem := ⟨args,rows,result,old.carry pass⟩
    obtain ⟨z,ret,pre,_,out,_⟩ := update_placed ht lay fits input live here limit
    have sub := footprint_sub J ht e.1 q e.2
    refine ⟨z,_,ret.enlarge sub,prefixIn_mono pre sub,?_⟩
    have next : Cached J (update (J.search ht) q e) z.mem := out.cache
    apply ih next
    intro y n cost last ticksEq bill
    apply finish y _ _ last
    · rw [totalTicks, ticksEq]
    · rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.sub_le_iff_le_add'.mpr ret.span.time) bill

/-- The chronological traversal starts with a single zero flag. All
possible intermediate replies, including all aborts, are covered. -/
theorem scheduled (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (xs : List (Reply a b c T)) (order : xs.map Prod.fst = Split.schedule a b c T)
    (empty : m 141 = 0) (L : ℕ) :
    Visits W L J X Y Z xs m (fun z k cost =>
      Answer J ht xs z.mem ∧ k = totalTicks J ht xs none ∧
      k ≤ (Split.schedule a b c T).length * (14*d+45) + 6 ∧ cost ≤ W.unit L * k) := by
  apply visits ht lay fits xs (q := none) empty
  intro z k cost out eq bill
  have count := congrArg List.length order
  rw [List.length_map] at count
  exact ⟨answer ht xs out,eq,by rw [eq,← count]; exact total_bound ..,bill⟩

/-- In particular, chronological records from the original search use
its exact output, independently of how those records were obtained. -/
theorem scheduled_records {σ : Type} (ht : 0 < T) (lay : Layout W a b c d T X Y Z w)
    (fits : Fits J w) (xs : List ((J.search ht).Record σ))
    (order : xs.map Split.Search.Record.block = Split.schedule a b c T)
    (empty : m 141 = 0) (L : ℕ) :
    let S := J.search ht
    Visits W L J X Y Z (replies S xs) m (fun z k cost =>
      TripleAt (S.output xs) z.mem ∧ (z.mem 141 = 0 ↔ ∀ e ∈ xs, e.run.result = none) ∧
      (z.mem 141 = 1 → z.mem 145 = J.cost (S.output xs)) ∧
      k ≤ (Split.schedule a b c T).length * (14*d+45) + 6 ∧ cost ≤ W.unit L * k) := by
  intro S
  apply visits ht lay fits (replies S xs) (q := none) empty
  intro z k cost out eq bill
  obtain ⟨ord,choice⟩ := records_choose S xs order
  have triple : TripleAt (((replies S xs).foldl (update S) none).getD S.fallback) z.mem :=
    out.triple
  have key : z.mem 141 = 1 →
      z.mem 145 = J.cost (((replies S xs).foldl (update S) none).getD S.fallback) := out.key
  rw [choice] at triple key
  refine ⟨triple,?_,key,?_,bill⟩
  · rw [out.usedFallback, missing_iff, replies, List.forall_mem_map]
  · have count := congrArg List.length ord
    rw [List.length_map] at count
    rw [eq,← count]
    exact total_bound ..

#print axioms totalTicks
#print axioms total_bound
#print axioms visits
#print axioms scheduled
#print axioms scheduled_records

end CVPRelease.Incumbent
