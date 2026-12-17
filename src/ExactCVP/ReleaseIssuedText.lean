import ExactCVP.ReleaseIssuedExit

/-! # The complete deterministic portion as a composable structured fragment -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory Program State bits)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)
open QueryRAM (inputBits)

open LinftySVP.Algorithm.Structured (fragment fragment_seq)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Text lowered ctl)
open QueryRAM (wireText wireWrites wireTicks capacity width)

variable {m n b q r p w l k : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {A Q : Basis m n} {H S : Program} {s u v : State}

/-- The same two deterministic texts can be used as one library fragment. -/
def text : Text := .seq wireText prologue

theorem image (pc : ℕ) (S : Program) :
    program pc S = fragment ctl (lowered text) pc ++ Decode.code (pc+137) S := by
  unfold program text QueryRAM.wireCode setup
  change _ = fragment ctl (.seq (lowered wireText) (lowered prologue)) pc ++ _
  rw [fragment_seq, QueryRAM.wire_size, List.append_assoc]

def window (p m n w l : ℕ) (a : ℤ) :=
  DenomRAM.window (max (p + capacity m n w) (frontier p l)) (max (width m n w) (bits a))

/-- Composition in one window. The tighter two-window bill used for
the actual run is independent of this convenience interface. -/
theorem runs {z : Memory} (lay : Layout b q r p m n) (entry : Entry b q r p e a X D z)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (fit : n ≤ (svpBits (Rect.computeQuery A D)).length) :
    let w := inputBits e X D
    let Q := Rect.computeQuery A D
    let l := (svpBits Q).length
    Runs (window p m n w l a) text z (wireTicks m n w + 12)
      (wireWrites r p m n l ∪ changes) (fun z =>
        QueryRAM.Encoded r p w Q z ∧ Descriptors p q n l a z ∧ Guest.Clean (out p l) z ∧
        QueryRAM.Input b q r e X D z) := by
  intro w Q l
  let W := window p m n w l a
  have upper : p + capacity m n w ≤ W.hi := le_max_left ..
  have lower : p ≤ W.hi := (Nat.le_add_right ..).trans upper
  have query : QueryRAM.Layout W b q r m n :=
    ⟨lay.leftHigh, lay.rightHigh, by have := lay.fieldHigh; omega, lay.leftEnd.trans lower,
      lay.rightEnd.trans lower, lay.fieldEnd.trans lower, lay.leftFree, lay.rightFree⟩
  have enc : OutStream.Layout W false r p (QueryRAM.count m n) (width m n w) :=
    ⟨lay.fieldHigh,lay.high,query.destEnd,upper,apart_disjoint (.inl lay.fieldEnd)⟩
  apply (QueryRAM.wire_run query entry.input rep (QueryRAM.inputBounds pos X D)
    (show width m n w ≤ W.width from le_max_left ..) entry.dest enc).seq
  intro y fr encoded
  have h := lay.ports entry fr encoded.source.header fit
  have room : frontier p l ≤ W.hi := le_max_right ..
  obtain ⟨t,first,regs⟩ := save_exact h.high h.below h.fits room
    (show bits a ≤ W.width from le_max_right ..) h.base h.header h.cols h.factor h.matrix
  obtain ⟨z,last,desc⟩ := address_exact h.high room regs
  have path : Edge.ExactRun W prologue y z 12 changes :=
    (first.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right)
  have keep := setup_frame path.frame
  have src := QueryRAM.wire_input query entry.input lay.high (apart_disjoint (.inl lay.leftEnd))
    (apart_disjoint (.inl lay.rightEnd)) fr
  have hi := lay.high
  have hb := lay.leftHigh
  have hq := lay.rightHigh
  refine path.runs ⟨encoded_of_same lay.fieldHigh hi lay.fieldEnd encoded
    (fun i lo _ => keep i (by omega)), desc, ?_, ?_⟩
  · intro i above
    exact (keep i (by unfold out at above; omega)).trans (lay.tail_clean entry.clean fr i above)
  · refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, fun i j => (keep _ (by omega)).trans (src.left i j),
      fun i j => (keep _ (by omega)).trans (src.right i j)⟩
    all_goals rw [keep _ (by decide)]
    all_goals first | exact src.args.rows | exact src.args.cols | exact src.args.left |
      exact src.args.right | exact src.args.dest | exact src.args.denom

/-- The combined write allowance is valid at every relocation, for
exactly the number of instructions taken before entering the service. -/
theorem Built.pre (h : Built H S s u v k p q r w a Q) :
    PrefixIn text s.mem (k+12) (wireWrites r p m n (svpBits Q).length ∪ changes) :=
  prefixIn_seq h.steps h.wire.pre h.prolog.pre

/-- A single physical prefix certificate at the actual deterministic
return count, with the same prefix split as the two itemized bills. -/
theorem Built.writes (h : Built H S s u v k p q r w a Q) :
    WritePrefix H s (k+12) (wireWrites r p m n (svpBits Q).length ∪ changes) :=
  writePrefix_append h.wire.law (writePrefix_mono h.wire.targets Finset.subset_union_left)
    (writePrefix_mono h.prolog.targets Finset.subset_union_right)

#print axioms text
#print axioms image
#print axioms runs
#print axioms Built.pre
#print axioms Built.writes

end CVPRelease.Issued
