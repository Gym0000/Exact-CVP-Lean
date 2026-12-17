import ExactCVP.ReleaseWarmConsumerBudget

/-!
# The charged header and the installed hot text in the same host

The postcondition of the library run fixes the memory of the physical
entry. In particular the movement rows installed at this entry are `us`.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open CVP.Parameters (Schedule Cost)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes)
open ReleaseImage (current hotArgs Source)
open ListHeaders (Side Retained inherited prefixRows)
open TapeRAM (Tape)
open HotPair (listPC lists)
open HotSetup (finish)
open TrialTable (coldPairs hotPairs)

variable {m n p f b J F pc grant : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {side : Side} {P Z : Program} {s z y v : State}
  {cap : Cost}

theorem lists_placed (site : Guest.Placed P s.pc (HotPair.program c Z s.pc))
    (next : y.pc = s.pc+820) : Guest.Placed P y.pc (lists y.pc) := by
  unfold HotPair.program at site
  have after := Compile.placed_right site
  rw [HotSetup.code_length, ← next] at after
  unfold HotPair.searchCode at after
  exact Compile.placed_left after

theorem slot_placed (site : Guest.Placed P pc (lists pc)) (side : Side) :
    Guest.Placed P (listPC side pc) (ListInvoke.warm side.variant (listPC side pc)) := by
  unfold lists at site
  obtain ⟨_, _, left, _, _, _, _, right, _⟩ := HotFrames.placements site
  cases side
  · exact left
  · exact right

/-- No value in the other side's scratch registers or in the intervening
allocation is required. The live caller can have arbitrary code on either
side of the installed pair. -/
theorem install (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (r : HotPair.Setup (current A x) t w p f b us (hotArgs c n us.length J u q) s y)
    (arena : (top f m n grant).size ≤ cap n (cvpBits A t).length)
    (loc : s.pc.size ≤ cap n (cvpBits A t).length)
    (site : Guest.Placed P y.pc (lists y.pc))
    (old : Retained (finish f m n) y.mem v.mem)
    (keep : ∀ i ∈ inherited side, v.mem i = y.mem i)
    (cursor : v.mem 212 = (F : ℤ)) (clean : Guest.Clean F v.mem) (live : v.halted = false)
    (room : F+grant ≤ top f m n grant) (here : v.pc = listPC side y.pc) :
    let D := request c A t x us u q w p f side
    let a := args c n us.length J u q p f F m side
    let view := side.view f (current A x) t w
    let k := side.variant
    let fee := ListHeaders.price k m n a view v.pc
    ∃ out : State,
      Runs (ListHeaders.window m n a view) (ListHeaders.text k) v.mem 24
        (ListHeaders.writes k) (fun mem => mem = out.mem ∧
          ListHeaders.Result k m n a view v.mem mem ∧ prefixRows mem n = us) ∧
      PrefixIn (ListHeaders.text k) v.mem 24 (ListHeaders.writes k) ∧
      WritePrefix P v 24 (ListHeaders.writes k) ∧
      SameOutside (ListHeaders.writes k) v.mem out.mem ∧
      run P 24 v = PMF.pure out ∧ out.pc = listPC side y.pc + 24 ∧
      ListSpine.Entry D F view.columns a.cache out ∧
      Guest.Placed P out.pc (ListSpine.hot out.pc) ∧
      DenomRAM.Billed P v out 24 ∧ TapeRAM.PrefixSafe P v 24 fee (ListHeaders.writes k) ∧
      out.time ≤ v.time + fee ∧ fee ≤ headerTime cap n (cvpBits A t).length := by
  intro D a view k fee
  have low := old.frontier r.ready (ListHeaders.rows_base r.rows) clean
  have upper := (bounds h hu hq r arena loc side low room).2.2
  rw [← here] at upper
  have put := slot_placed site side
  rw [← here, ListInvoke.warm] at put
  obtain ⟨start, rows, _⟩ := HotPair.enter r old keep cursor clean live
  obtain ⟨out, path⟩ := ListHeaders.deliver start.input start.data start.layout.moves
    start.valid start.clean start.live (Compile.placed_left put)
  have eq : ListInvoke.request a view (current A x) (side.query (current A x) t w) v.mem = D :=
    request_eq (J := J) (F := F) v.mem rows
  have job : ListSpine.Entry D F view.columns a.cache out := by
    rw [← eq]
    exact ListInvoke.entered start path
  have full : prefixRows out.mem n = us := path.moves.trans rows
  have tail := Compile.placed_right put
  rw [ListHeaders.length, ← path.next] at tail
  have pc := path.next.trans (congrArg (· + ListHeaders.ticks side.variant) here)
  rw [← side.duration]
  exact ⟨out, path.exactPath.runs ⟨rfl, path.result, full⟩, path.prefixIn, path.targets,
    path.frame, path.deterministic, pc, job, tail, path.bill, path.prefix_safe, path.cost, upper⟩

#print axioms ListHeaders.text
#print axioms ListHeaders.code
#print axioms ListSpine.hot
#print axioms ListInvoke.warm
#print axioms HotPair.lists
#print axioms HotPair.program
#print axioms lists_placed
#print axioms slot_placed
#print axioms install

end CVPRelease.WarmConsumer
