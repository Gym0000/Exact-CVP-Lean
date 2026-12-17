import ExactCVP.ReleaseLayerPricePath

/-! # Joining returns with different pricing windows

The combined window certifies the operands and addresses. Actual time is
charged separately for each piece, so the largest unit price is never
multiplied by the sum of all the running times.
-/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open EndLeaf.Boundary (host_at)

variable {W V : Window} {a b : Text} {s u z : State} {i j k w : ℕ} {E F : Finset ℕ}

/-- Replicate the very same physical run in a larger analysis window. -/
theorem widen (r : PickRow.Return W a s z k E) (hi : W.hi ≤ V.hi)
    (wide : W.width ≤ V.width) : PickRow.Return V a s z k E := by
  have steps := Decode.widen r.steps hi wide
  obtain ⟨v,_,enlarged⟩ := PickRow.returning r.start steps r.frame r.written
  have site := host_at s.pc a []
  have eq := ExpLoop.same_state ((enlarged.placed _ site _ le_rfl).run.symm.trans
    (r.placed _ site _ le_rfl).run)
  exact eq ▸ enlarged

structure Segment (a : Text) (s z : State) (E : Finset ℕ) (price : ℕ) : Prop where
  path : ∃ W k, PickRow.Return W a s z k E
  time : z.time ≤ s.time + price

namespace Segment

theorem join (r : Segment a s u E i) (t : Segment b u z F j) :
    Segment (.seq a b) s z (E ∪ F) (i+j) := by
  obtain ⟨U,m,f⟩ := r.path
  obtain ⟨T,n,g⟩ := t.path
  let B : Window := ⟨258,max U.hi T.hi,max U.width T.width,by decide⟩
  have left := widen (V := B) f (le_max_left ..) (le_max_left ..)
  have right := widen (V := B) g (le_max_right ..) (le_max_right ..)
  exact ⟨⟨B,m+n,left.seq right⟩,t.time.trans
    ((Nat.add_le_add_right r.time j).trans (Nat.add_assoc ..).le)⟩

theorem live (r : Segment a s z E i) : z.halted = false := by
  obtain ⟨_,_,h⟩ := r.path
  exact h.live

theorem pc (r : Segment a s z E i) : z.pc = s.pc + (lowered a).size := by
  obtain ⟨_,_,h⟩ := r.path
  exact h.pc

theorem frame (r : Segment a s z E i) : SameOutside E s.mem z.mem := by
  obtain ⟨_,_,h⟩ := r.path
  exact h.frame

theorem install (r : Segment a s z E i) (det : RSA.Machine.Primitives.coinFree (lowered a) = true)
    {P : Program} (site : Guest.Placed P s.pc (image a s.pc)) :
    ∃ W k, PickRow.Charged W P a s z k i i E := by
  obtain ⟨W,k,h⟩ := r.path
  have seen : z ∈ (LinftySVP.Algorithm.run P k s).support := by
    rw [(h.placed _ site _ le_rfl).run]
    simp
  have le := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks seen r.live).trans r.time)
  exact ⟨W,k,charged h det le r.time site⟩

theorem copy {links : List Transfers.Link} (valid : Transfers.valid links)
    (small : Transfers.bounded links w s.mem) (start : s.halted = false) :
    ∃ z, Segment (transfer links) s z (Transfers.touched links) (Transfers.price links w) ∧
      Transfers.loaded links s.mem z.mem := by
  have size : (lowered (transfer links)).size = links.length + 1 := by
    have eq := Transfers.length links s.pc
    rw [Transfers.program, ScheduleRAM.code_length] at eq
    exact eq
  have spec : Contract s (Transfers.program links s.pc) (links.length+1) (Transfers.price links w)
      (fun z => Transfers.loaded links s.mem z.mem) := by
    intro P site
    obtain ⟨z,r,call,h⟩ := Transfers.execute valid small start site
    exact ⟨z,call,r.next,h⟩
  obtain ⟨W,z,k,r,got,_,time⟩ := (transfer_path valid small).matching start rfl size spec
  exact ⟨z,⟨⟨W,k,r⟩,time⟩,got⟩

end Segment

#print axioms widen
#print axioms Segment.join
#print axioms Segment.install
#print axioms Segment.copy
end CVPRelease.LayerPrice
