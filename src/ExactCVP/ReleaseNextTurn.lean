import ExactCVP.ReleaseTurnTable
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseSmallDispatch
import ExactCVP.ReleaseNextTurnGrid
import ExactCVP.ReleaseNextTurnFixture

/-!
# Live dispatch of one chronological CVP request

`program pc donePC directPC hotPC pickedPC` has 33 ordinary instructions.
The five fixed arithmetic texts are verified by `Checked.library`. The
absolute branches are physical jumps in the enclosing program. The four
paths all return live, with exact fuel and a charge of at most
`ticks * (1 + 3*(B+10) + (B+13)^2)` for the active binary length sum B.

| Path | Ticks | Indirect words read | Additional output |
| --- | ---: | --- | --- |
| done | 3 | none | unchanged cursor and count |
| picked | 15 | descriptor | 217, 225, 212 |
| direct | 18 | descriptor and first pair | 152 through 155 |
| hot | 21 | descriptor, second pair, first pair | 152 through 157 |

`done` needs only the zero counter and live placement. The nonempty
paths `picked`, `direct`, and `hot` all update 150 and 151. The exact
scratch sets are in `Action.writes`. No path writes a high word.

* `dispatch` accepts the minimal branch inputs.
* `release` uses the live resident suffix and returns the next invariant.
* `of_resident`, `every_suffix`, and `release_suffix` connect the producer.
* `start` also composes the actual materializer and first dispatch.
* `order_suffix` and `grid_handoff` identify every action by list position.
-/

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
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {m : Memory} {X Y N f d F n L k : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {P : Program} {s t : State} {e : Exits} {a : Action}

/-- Readback specification for the branch and its active operands. -/
def peek (m : ℕ → ℤ) : Action :=
  if m 151 = 0 then .done else resolve m (readAt m (m 150).toNat)

theorem Head.read_eq {r : Request} (h : Head d k r m) :
    peek m = resolve m r := by
  have nonempty : m 151 ≠ 0 := by rw [h.count]; omega
  simp [peek,nonempty,h.base,TurnTable.readAt,h.tag,h.left,h.right]

theorem Input.peek_eq (h : Input m d k a) : peek m = a := by
  cases h with
  | done _ zero => simp [peek,zero]
  | pick head free rank _ _ =>
    rw [head.read_eq]
    simp [resolve,TurnTable.fallback,free,rank]
  | direct head row =>
    rw [head.read_eq]
    simp [resolve,row.pair_eq]
  | hot head cold hot tags =>
    rw [head.read_eq]
    simp [resolve,cold.pair_eq,hot.pair_eq,tags]

theorem Input.unique {a' : Action} (h : Input m d k a) (g : Input m d k a') : a = a' :=
  h.peek_eq.symm.trans g.peek_eq

/-- Physical entry on a live suffix. The address inequality is used to
bound reads below F. The branch theorems themselves do not need it. -/
theorem release (h : Table s.mem X xs Y ys N d rs) (ports : Ports s.mem F n L)
    (below : d+3*rs.length ≤ F) (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    let a := peek s.mem
    let k := rs.length
    let B := a.width s.pc e d k
    let cost := a.fee s.pc e d k
    a = current s.mem rs ∧ a.wire = rs.head? ∧ read s.mem = rs ∧
    ∃ t, Result P e s t d k a ∧ Local P s t cost ∧ run P a.ticks s = PMF.pure t ∧
      t.pc = a.target e ∧ t.halted = false ∧ t.time ≤ s.time + cost ∧
      t.mem 150 = ((d+a.advance:ℕ):ℤ) ∧ t.mem 151 = ((k-1:ℕ):ℤ) ∧
      a.output s.mem t.mem ∧ SameOutside a.writes s.mem t.mem ∧ Kept a s.mem t.mem ∧
      WritePrefix P s a.ticks a.writes ∧ TapeRAM.Accesses P s a.ticks (a.reads d) a.writes ∧
      Chunks.Follows P s (a.trace d) ∧ (a.trace d).filterMap id = a.loads d ∧
      (∀ i ∈ a.reads d, i < F) ∧ (∀ z ∈ a.loads d, InRange s.mem F z) ∧
      AtSteps P a.ticks s (FitsPrice (B+10) (B+12)) ∧
      (∀ j ≤ a.ticks, ∀ v ∈ (run P j s).support,
        v.halted = false ∧ SameOutside a.writes s.mem v.mem ∧ Kept a s.mem v.mem ∧
          v.time ≤ s.time + cost) ∧
      Table t.mem X xs Y ys N (d+a.advance) rs.tail ∧ read t.mem = rs.tail ∧
      Ports t.mem (nextFront F a) n L ∧ d+a.advance+3*rs.tail.length ≤ nextFront F a ∧
      Input t.mem (d+a.advance) rs.tail.length (peek t.mem) ∧
      (∀ {α : Type} (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (z : α),
        a.view D H z = (TurnTable.decode s.mem D H z).head? ∧
        TurnTable.decode t.mem D H z = (TurnTable.decode s.mem D H z).tail) ∧
      ∀ fuel, run P (a.ticks+fuel) s = run P fuel t := by
  obtain ⟨input,wire⟩ := h.input ports
  obtain ⟨t,path,paid,_,after,readback,ports',next⟩ := h.dispatch ports live here
  rw [input.peek_eq]
  refine ⟨rfl,wire,h.read_eq,t,path,paid,path.law,path.path.pc,paid.live,paid.time,
    path.cursor,path.remaining,path.out,path.frame,path.preserved,path.access.2,path.access,
    path.path.follows,Action.transfers ..,input.read_bound ports.high below ports.clean,
    input.load_bound below ports.clean,?_,fun _ hj _ hv => path.prefix_at hj hv,
    after,readback,ports',?_,?_,fun D H z => ⟨h.head_view D H z,h.tail_view D H z path⟩,
    path.resume⟩
  · rw [← Action.length _ d]
    exact path.path.priced
  · have grow : F ≤ nextFront F (current s.mem rs) := by
      have p := ports.free
      generalize current s.mem rs = a at input ⊢
      generalize rs.length = count at input
      cases input with
      | pick _ free _ _ _ => simp only [nextFront]; omega
      | _ => exact le_rfl
    rw [current_advance,List.length_tail,List.length_take]
    omega
  · rw [next.peek_eq]
    exact next

/-- The producer's exact frontier covers every remaining descriptor.
This formulation assumes the returned high arrays directly. Theorems
`of_resident` and `materialized` transport entry arrays to that state. -/
theorem release_suffix (out : TurnTable.Result X xs.length Y ys.length N f m)
    (hf : 258 ≤ f) (cold : Rows m X xs) (hot : Rows m Y ys)
    (rank : m 240 = (n:ℤ)) (tags : m 122 = (L:ℤ))
    (clean : Guest.Clean (f+3*count xs.length ys.length N) m)
    (eq : requests X xs.length Y ys.length N = skip ++ rest)
    (mem : s.mem = atSuffix m f skip rest) (live : s.halted = false)
    (here : At P s.pc (code s.pc e)) :
    let d := f+3*skip.length
    let F := f+3*count xs.length ys.length N
    let a := peek s.mem
    d+3*rest.length = F ∧ a.wire = rest.head? ∧ Input s.mem d rest.length a ∧
    ∃ t, Result P e s t d rest.length a ∧ Local P s t (a.fee s.pc e d rest.length) ∧
      Table t.mem X xs Y ys N (d+a.advance) rest.tail ∧
      Ports t.mem (nextFront F a) n L ∧
      AtSteps P a.ticks s (fun v i => (∀ j ∈ TapeRAM.sources v i, j < F) ∧
        ∀ z, Chunks.indirect v (some i) = some z → InRange s.mem F z) := by
  intro d F
  have len := TurnTable.requests_length X xs.length Y ys.length N
  rw [eq,List.length_append] at len
  have cover : d+3*rest.length = F := by unfold d F; omega
  have p : Ports m F n L := ⟨out.next,rank,tags,by unfold F; omega,clean⟩
  have tab := (of_result out hf cold hot).atSuffix eq
  have ports := p.atSuffix f skip rest
  rw [← mem] at tab ports
  obtain ⟨input,wire⟩ := tab.input ports
  obtain ⟨t,path,paid,_,post,_,hp,_⟩ := tab.dispatch ports live here
  rw [input.peek_eq]
  exact ⟨cover,wire,input,t,path,paid,post,hp,path.access_bound input ports.high cover.le ports.clean⟩

/- The fixed images and the definitions of their charges. -/
#print axioms stopOps
#print axioms fetchOps
#print axioms pickOps
#print axioms directOps
#print axioms hotOps
#print axioms code
#print axioms program
#print axioms linked
#print axioms Action.width
#print axioms Action.fee
#print axioms peek
/- Auxiliary facts not already checked in the individual stages. -/
#print axioms Action.length
#print axioms Action.transfers
#print axioms Boundary.fixture_data
#print axioms Boundary.site
#print axioms Boundary.update_clean
#print axioms Checked.exactRun
#print axioms Exit.localRun
#print axioms Head.range
#print axioms Head.read_eq
#print axioms Input.peek_eq
#print axioms Input.read_bound
#print axioms Origin.valid
#print axioms Paid.frame
#print axioms Paid.localRun
#print axioms Paid.mono
#print axioms Paid.prefix_at
#print axioms Paid.resume
#print axioms Paid.writes
#print axioms Ports.atSuffix
#print axioms Result.access
#print axioms Result.frame
#print axioms Result.law
#print axioms Result.ports
#print axioms Result.preserved
#print axioms Result.resume
#print axioms Row.below
#print axioms Row.keep
#print axioms Row.pair_eq
#print axioms Row.range
#print axioms Rows.data
#print axioms Rows.keep
#print axioms Table.head
#print axioms Table.head_view
#print axioms Table.read_eq
#print axioms addr_eq
#print axioms block_price
#print axioms block_size
#print axioms capacity
#print axioms code_length
#print axioms current_advance
#print axioms embedded
#print axioms fetch_high
#print axioms inside
#print axioms interpreted_same
#print axioms kept
#print axioms linked_length
#print axioms linked_placed
#print axioms no_coin
#print axioms offset
#print axioms ordinary
#print axioms ratio
#print axioms room
#print axioms rows_of_pack
#print axioms unit_eq
#print axioms view_resolve
#print axioms words_suffix

/- Public execution contracts and boundary runs. -/
#print axioms Checked.library
#print axioms Checked.place
#print axioms done
#print axioms picked
#print axioms direct
#print axioms hot
#print axioms dispatch
#print axioms Input.unique
#print axioms Result.unique
#print axioms Result.access_bound
#print axioms Result.priced
#print axioms Result.peak
#print axioms Result.tolerance
#print axioms every_suffix
#print axioms order_suffix
#print axioms grid_handoff
#print axioms start
#print axioms release
#print axioms release_suffix
#print axioms Boundary.exhausted
#print axioms Boundary.all_zero
#print axioms Boundary.cold_only
#print axioms Boundary.last_hot
#print axioms Boundary.duplicates
#print axioms Boundary.alias_zero_margin
#print axioms Boundary.equality
#print axioms Boundary.interior_pick
#print axioms Boundary.relocated_last

end CVPRelease.NextTurn
