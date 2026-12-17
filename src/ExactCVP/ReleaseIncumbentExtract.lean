import ExactCVP.ReleaseIncumbentAbort

/-! # Physical extraction with a distinct fallback tag -/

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

def fallback (J : Split.IntInput a b c d) : TripleIndex a b c :=
  (⟨0,J.ha⟩,⟨0,J.hb⟩,⟨0,J.hc⟩)

structure TripleAt (p : TripleIndex a b c) (m : Memory) : Prop where
  x : m 142 = (p.1.val : ℤ)
  y : m 143 = (p.2.1.val : ℤ)
  z : m 144 = (p.2.2.val : ℤ)

/-- The tag is essential because a real winner may itself be the origin. -/
structure Extracted (J : Split.IntInput a b c d) (q : Option (TripleIndex a b c))
    (m : Memory) : Prop where
  cache : Cached J q m
  triple : TripleAt (q.getD (fallback J)) m
  usedFallback : m 141 = 0 ↔ q = none
  found : m 141 = 1 ↔ q.isSome = true
  key : m 141 = 1 → m 145 = J.cost (q.getD (fallback J))

theorem extract_exact (room : 256 < W.hi) (old : Cached J q m) :
    ∃ u, ExactRun W extractText m u (extractTicks q) extractWrites ∧ Extracted J q u := by
  cases q with
  | none =>
    change m 141 = 0 at old
    have off : ¬0 < m 141 := by omega
    have wide : bits (m 141) ≤ (W.env 0).width := by rw [old]; exact Nat.zero_le _
    have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
    have safe : safeBlock W zeroOps m := by
      simp [zeroOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
        operands, zero]
      omega
    have dest : writesIn extractWrites zeroOps m := by
      simp [zeroOps, writesIn, Named.Op.lower, Op.writeAddress, mem_extract]
    have path := nonpositive (r := r[141]) (yes := .skip) (ExactRun.ofBlock _ safe dest)
      off room wide (by decide)
    have flag := (path.frame 141 (by decide)).trans old
    refine ⟨_,path,flag,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp [zeroOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, fallback, old]
  | some p =>
    have flag : m 141 = 1 := old.1
    have on : 0 < m 141 := by omega
    have wide : bits (m 141) ≤ (W.env 0).width := by rw [flag]; exact Writer.word_one W
    have path := positive (r := r[141]) (no := block zeroOps) (skip_exact W extractWrites m)
      on room wide
    exact ⟨m,path,old,⟨old.2.1,old.2.2.1,old.2.2.2.1⟩,by simp [flag],
      by simp [flag],fun _ => old.2.2.2.2⟩

theorem extract_run (room : 256 < W.hi) (old : Cached J q m) :
    Runs W extractText m (extractTicks q) extractWrites (Extracted J q) := by
  obtain ⟨_,path,res⟩ := extract_exact room old
  exact path.runs res

theorem extract_placed (room : 256 < W.hi) (old : Cached J q s.mem)
    (live : s.halted = false) (here : At H s.pc (extractCode s.pc)) (limit : s.pc + 6 ≤ L) :
    ∃ z, Return W L H s z 6 (extractTicks q) extractWrites ∧
      PrefixIn extractText s.mem (extractTicks q) extractWrites ∧
      SameOutside extractWrites s.mem z.mem ∧ Extracted J q z.mem ∧
      z.time ≤ s.time + W.unit L * 6 := by
  have bound : extractTicks q ≤ 6 := by cases q <;> simp [extractTicks]
  obtain ⟨u,path,out⟩ := extract_exact room old
  obtain ⟨z,ret,eq⟩ := place path live here limit
  exact ⟨z,ret,path.writes,eq.symm ▸ path.frame,eq.symm ▸ out,
    ret.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

/-- Agreement with the right fold and the exact fallback criterion, stated
on the physical registers. A successful answer retains the correct key. -/
structure Answer (J : Split.IntInput a b c d) (ht : 0 < T)
    (xs : List (Reply a b c T)) (m : Memory) : Prop where
  triple : TripleAt ((J.search ht).choose (xs.map (liftReply (J.search ht)))) m
  empty : m 141 = 0 ↔ ∀ e ∈ xs, e.2 = none
  zero : m 141 = 0 → m 142 = 0 ∧ m 143 = 0 ∧ m 144 = 0
  reported : m 141 = 1 ↔ ∃ e ∈ xs, e.2 ≠ none
  key : m 141 = 1 → m 145 = J.cost ((J.search ht).choose (xs.map (liftReply (J.search ht))))

theorem answer (ht : 0 < T) (xs : List (Reply a b c T))
    (h : Extracted J (xs.foldl (update (J.search ht)) none) m) : Answer J ht xs m := by
  let S := J.search ht
  have final : (xs.foldl (update S) none).getD (fallback J) = S.choose (xs.map (liftReply S)) :=
    foldl_choose S xs
  have triple := h.triple
  have key := h.key
  rw [final] at triple key
  refine ⟨triple,h.usedFallback.trans (missing_iff S xs),?_,?_,key⟩
  · intro flag
    have coords := h.triple
    rw [h.usedFallback.mp flag] at coords
    exact ⟨coords.x,coords.y,coords.z⟩
  · rw [h.found, Option.isSome_iff_ne_none, ne_eq, missing_iff]
    push Not
    rfl

#print axioms fallback
#print axioms extract_exact
#print axioms extract_run
#print axioms extract_placed
#print axioms answer

end CVPRelease.Incumbent
