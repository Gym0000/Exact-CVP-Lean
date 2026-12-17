import ExactCVP.ReleaseLayerPriceText

/-! # Matching a structured write certificate to a local price

A live return at the end of a host is unique. Testing the existing local
contract in a host ending just there therefore identifies the output of
the structured path, including the clock and peak. The resulting return
still works in every host, even one with a nonempty continuation.
-/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open FlagImage (Local)
open Edge (ExactRun)

variable {a : Text} {u : Memory} {E : Finset ℕ} {s z : State} {W : Window}
    {c : Program} {d fee fuel : ℕ} {post : State → Prop}

/-- Keep the write prefix and the exact number of steps together. -/
def Path (a : Text) (u : Memory) (E : Finset ℕ) : Prop :=
  ∃ W v k, ExactRun W a u v k E

theorem transfer_path {links : List Transfers.Link} {w : ℕ}
    (h : Transfers.valid links) (bound : Transfers.bounded links w u) :
    Path (transfer links) u (Transfers.touched links) := by
  obtain ⟨v,check,_⟩ := Transfers.prepare h bound
  exact ⟨_,v,_,check.exactRun rfl⟩

/-- A local contract available at every placement, at the current PC. -/
def Contract (s : State) (c : Program) (d fee : ℕ) (post : State → Prop) : Prop :=
  ∀ P, Guest.Placed P s.pc c → ∃ z, Local P s z fee ∧ z.pc = s.pc+d ∧ post z

theorem match_return {k : ℕ} (ret : PickRow.Return W a s z k E)
    (eq : image a s.pc = c) (len : (lowered a).size = d) (spec : Contract s c d fee post) :
    post z ∧ k ≤ fee ∧ z.time ≤ s.time + fee := by
  subst c d
  let P : Program := List.replicate s.pc .halt ++ image a s.pc
  have site : At P s.pc (image a s.pc) := by
    simpa only [List.length_replicate, Nat.zero_add] using (At.self P).right
  have length : P.length = s.pc + (lowered a).size := by
    unfold P
    rw [List.length_append, List.length_replicate, image, fragment_length]
  have actual := (ret.placed P site _ le_rfl).run
  obtain ⟨y,h,pc,out⟩ := spec P site
  obtain ⟨j,_,runY⟩ := h.run
  have seen : y ∈ (run P j s).support := by rw [runY]; simp
  have same := Export.return_unique actual ret.live (ret.pc.trans length.symm)
    seen h.live (pc.trans length.symm)
  subst y
  have member : z ∈ (run P k s).support := by rw [actual]; simp
  exact ⟨out,Nat.le_of_add_le_add_left
    ((PublicCopy.live_ticks member ret.live).trans h.time),h.time⟩

theorem Path.matching (path : Path a s.mem E) (live : s.halted = false)
    (eq : image a s.pc = c) (len : (lowered a).size = d) (spec : Contract s c d fee post) :
    ∃ W z k, PickRow.Return W a s z k E ∧ post z ∧ k ≤ fee ∧ z.time ≤ s.time + fee := by
  obtain ⟨W,v,k,r⟩ := path
  obtain ⟨z,_,ret⟩ := PickRow.returning live r.steps r.frame r.writes
  exact ⟨W,z,k,ret,match_return ret eq len spec⟩

/-- Preserve the original sum of local charges, even though the windows
used to combine the step certificates may be larger. -/
theorem charged (r : PickRow.Return W a s z fuel E) (det : coinFree (lowered a) = true)
    (ticks : fuel ≤ fee) (time : z.time ≤ s.time + fee)
    {P : Program} (site : Guest.Placed P s.pc (image a s.pc)) :
    PickRow.Charged W P a s z fuel fee fee E := by
  have span := r.placed P site _ le_rfl
  obtain ⟨q,ops,tr⟩ := WeighAll.trace_of_steps det r.steps r.start site span.run
  exact ⟨r,site,ticks,span.run,r.written P s rfl r.start site,span.prefix,
    ⟨q,ops,tr,tr.time⟩,span.time,time,(WeighAll.trace_peak tr).trans (by omega)⟩

#print axioms Path.matching
#print axioms match_return
#print axioms charged
end CVPRelease.LayerPrice
