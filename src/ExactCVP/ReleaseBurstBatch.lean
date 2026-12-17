import ExactCVP.ReleaseBurstCalls

/-! Join the placed spans and write prefixes. The only separation needed
of the parent is that it leave the allocated output interval alone. Its
writes to side arrays and the argument registers are charged to its links. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {L C t l r : ℕ} {P : Program} {s z y f : State} {E : Finset ℕ}
variable {e : Request u} {es : List (Request u)}

theorem Link.frame (h : Link w L P E z y t) : SameOutside E z.mem y.mem := by
  apply h.writes.frame _ le_rfl y
  rw [h.span.run]
  simp

theorem before_sub : footprint q k ⊆ writes q (k+n) :=
  footprint_sub.trans (Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega)))

theorem after_sub : writes (q+3*k) n ⊆ writes q (k+n) :=
  Finset.union_subset_union (Finset.Subset.refl _) (rg_subset (by omega) (by omega))

theorem output_disjoint (sep : Disjoint E (rg q (3*B))) (bound : k ≤ B) :
    Disjoint E (rg (q+3*k) (3*(B-k))) :=
  Disjoint.mono_right (rg_subset (by omega) (by omega)) sep

theorem keep_emitted {hs : List (Chronology.Hit u)}
    (high : 256 < q) (len : hs.length = k) (bound : k ≤ B)
    (sep : Disjoint E (rg q (3*B))) (written : WordsAt z.mem q (encode hs))
    (link : Link w L P E z y l) (fr : SameOutside (E ∪ writes (q+3*k) n) y.mem f.mem) :
    WordsAt f.mem q (encode hs) := by
  apply wordsAt_frame written ((link.frame.mono Finset.subset_union_left).trans fr)
  rw [encode_length,len,Finset.disjoint_union_left]
  refine ⟨Disjoint.mono_right (rg_mono (by omega)) sep,?_⟩
  apply Finset.disjoint_left.mpr
  intro x mem hx
  rw [mem_writes, mem_regs] at mem
  rw [mem_rg] at hx
  omega

theorem batch_cons (entry : Entry w L P e B q s)
    (path : Placed w L P s e.p e.row e.i e.right B q z)
    (link : Link w L P E z y l)
    (tail : Batch w L P E es (B-e.count B) (q+3*e.count B) y f r)
    (sep : Disjoint E (rg q (3*B))) :
    Batch w L P E (e :: es) B q s f (l+r) := by
  let n := e.count B
  have le : n ≤ B := min_le_left _ _
  have clocks : bill B (e :: es)+(l+r) = ticks n + (l + (bill (B-n) es + r)) := by
    rw [bill_cons]
    dsimp [n]
    omega
  refine ⟨⟨z,y,l,r,rfl,entry,path,link,tail.route⟩,tail.live,?_,?_,?_,?_⟩
  · rw [clocks]
    exact path.span.join (link.span.join tail.span)
  · rw [clocks, used_cons]
    exact writePrefix_append path.span.run
      (writePrefix_mono path.writes (before_sub.trans Finset.subset_union_right))
      (writePrefix_append link.span.run (writePrefix_mono link.writes Finset.subset_union_left)
        (writePrefix_mono tail.writes
          (Finset.union_subset_union (Finset.Subset.refl _) after_sub)))
  · rw [used_cons, ← Nat.sub_sub, Nat.mul_add, ← Nat.add_assoc]
    exact tail.cursor
  · rw [output]
    have head : WordsAt z.mem q (encode (e.hits B)) := path.value.out
    have data := keep_emitted (f := f) entry.layout.dst (e.hits_length B) le sep head link tail.frame
    exact append_output data (by rw [e.hits_length]; exact tail.out)

theorem Route.batch (h : Route w L P E es B q s z t)
    (sep : Disjoint E (rg q (3*B))) : Batch w L P E es B q s z t := by
  induction es generalizing B q s t with
  | nil =>
    obtain ⟨rfl,rfl,live,cur⟩ := h
    refine ⟨⟨rfl,rfl,live,cur⟩,live,?_,?_,?_,wordsAt_nil _ _⟩
    · change Span w L P z z 0
      exact ⟨rfl,by intro j hj; omega,by simp⟩
    · intro j hj
      change j < 0 at hj
      omega
    · simpa [used,counts] using cur
  | cons e es ih =>
    obtain ⟨v,y,l,r,rfl,entry,path,link,rest⟩ := h
    exact batch_cons entry path link (ih rest (output_disjoint sep (min_le_left ..))) sep

/-- End-to-end continuation rule. It gives one real run, the concatenated
physical triples, all intermediate placements, the exact burst charge,
a separate count for the parent's instructions and the final cursor. -/
theorem Calls.run (h : Calls w L P E es B q s C)
    (sep : Disjoint E (rg q (3*B))) :
    ∃ z t, t ≤ C ∧ Batch w L P E es B q s z t ∧
      bill B es + t ≤ 8*es.length + 20*B + C ∧
      z.time ≤ s.time + w.unit L * (8*es.length + 20*B + C) := by
  obtain ⟨z,t,bound,route⟩ := h.realize
  have batch := route.batch sep
  exact ⟨z,t,bound,batch,Nat.add_le_add (bill_le ..) bound,batch.charge bound⟩

end CVPRelease.Burst

