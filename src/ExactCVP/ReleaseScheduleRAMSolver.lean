import ExactCVP.ReleaseScheduleRAMSequence

/-! # Pricing a trace with certified physical frontier returns

The external body can update its incumbent after the signed solver. For
the displacement estimate it suffices that 220 still names the returned
bank at the epilogue. The signed answer and its success probability play
no role in this calculation.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T w i : ℕ} {l : Locations} {H Z : Program} {s v t : State}
  {J : Split.IntInput a b c d} {τ : ℕ → ℕ} {g : BlockId a b c T}
  {rs : List (Round a b c T)} {r : Round a b c T}

/-- The actual handoff data retained for a round. In particular the height
is that of the encoded signed instance for the observed ID. -/
def SolverFrontier (H Z : Program) (τ : ℕ → ℕ) (w : ℕ) (J : Split.IntInput a b c d)
    (r : Round a b c T) : Prop :=
  let W := J.weights r.id
  ∃ (l : Locations) (v : State) (y : Flow.Exit (Option (Coord T))),
    FullTile.Return H r.selected v l w J r.id ∧
    SignedRAM.End Z τ v (FullTile.base l.pad T d) (Edge.accWidth w d)
      (height (encode W.ab W.bc W.ca)) y ∧
    r.returned.mem 220 = y.state.mem 220

theorem Chain.valid (tr : Chain H s rs t) : ∀ r ∈ rs, Round.Valid H r := by
  induction tr with
  | done => simp
  | step ok _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mem
    · exact ok
    · exact ih _ mem

theorem SolverFrontier.growth (p : SolverFrontier H Z τ w J r) (valid : Round.Valid H r) :
    Grows (r.start.mem 111).toNat r.frontier T d w := by
  obtain ⟨l,v,y,tile,ret,free⟩ := p
  have came : r.start.mem 111 = (l.pad : ℤ) :=
    (valid.enter.frame 111 (by decide)).symm.trans tile.entry.original.regs.scratch
  apply round_growth valid tile.entry.bounds
  rw [came,Int.toNat_natCast]
  exact free.trans ret.free

/-- Full cost bound with no supplied width or growth assumption on the
frontiers and no caller PC bound. Only control clock intervals are summed. -/
theorem solver_traversal (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (init : Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v)
    (tr : Chain H v rs t) (ports : ∀ r ∈ rs, SolverFrontier H Z τ w J r) :
    let cap := totalBudget l a b c d T w
    rs.map Round.id = schedule a b c T ∧ rs.length = count a b c T ∧
    t.mem 150 = 0 ∧ t.mem 151 = (count a b c T : ℤ) ∧
    v.pc - s.pc + (rs.map Round.ticks).sum = cap.ticks ∧
    v.time - s.time + (rs.map Round.elapsed).sum ≤ cap.time ∧
    (t.mem 111).toNat ≤ reach l.pad (count a b c T) T d w ∧
    (t.mem 111).toNat.size ≤ uniformWidth l a b c d T w := by
  obtain ⟨order,_,_,len,_,zero,last,_⟩ := traversal h x init tr
  exact ⟨order,len,zero,last,traversal_paid h x init tr
    (fun q hq => (ports q hq).growth (tr.valid q hq))⟩

/-- Direct use of the epilogue at a physical signed return. The next
padding starts strictly above the old one. The complete original tables
and the clean tail at the returned bank are available to the next header. -/
theorem after_solver {y : Flow.Exit (Option (Coord T))}
    (cur : Cursor l a b c d T i s.mem) (visit : Visit i g s.mem)
    (tile : FullTile.Return H s v l w J g)
    (ret : let W := J.weights g
           SignedRAM.End Z τ v (FullTile.base l.pad T d) (Edge.accWidth w d)
             (height (encode W.ab W.bc W.ca)) y)
    (pl : Guest.Placed H y.state.pc epilogueCode) :
    let W := J.weights g
    let f := nextPad l.pad T d (height (encode W.ab W.bc W.ca))
    ∃ t, Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites y.state t ∧
      t.mem 111 = y.state.mem 220 ∧ t.mem 111 = (f : ℤ) ∧ Grows l.pad f T d w ∧
      Cursor {l with pad := f} a b c d T (i+1) t.mem ∧
      Sources {l with pad := f} J t.mem ∧
      Remaining t.mem ((schedule a b c T).drop (i+1)) ∧
      (∀ j, 141 ≤ j → j ≤ 145 → t.mem j = y.state.mem j) := by
  obtain ⟨_,back,selected,free,_,src⟩ := signed_return cur visit tile ret
  have h : Positive a b c T := ⟨J.ha,J.hb,J.hc,tile.entry.pos⟩
  rw [← epilogue_image y.state.pc] at pl
  obtain ⟨t,mv,e,next,data,_,tail,keep⟩ := forward h back selected free src ret.live pl
  exact ⟨t,mv,e.copied,e.frontier,physical_growth tile.entry.bounds g l.pad,next,data,tail,keep⟩

#print axioms SolverFrontier.growth
#print axioms solver_traversal
#print axioms after_solver

end CVPRelease.ScheduleRAM
