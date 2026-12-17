import ExactCVP.ReleaseLeafBatchTwo

/-! The two fixed images and an input-only specialization. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

/-- Place the producer at an arbitrary PC. -/
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

/-- Place the producer followed by the independent three-register scanner. -/
def fullImage (pc : ℕ) : Program := fragment ctl (lowered fullText) pc

theorem image_length (pc : ℕ) : (image pc).length = 565 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,text_size]

theorem fullImage_length (pc : ℕ) : (fullImage pc).length = 576 := by
  rw [fullImage,LinftySVP.Algorithm.Structured.fragment_length,full_size]

theorem placement {pc : ℕ} (code : At P pc (image pc)) :
    At P (pc+13) (fragment ctl (lowered freshText) (pc+13)) := by
  have test : At P (pc+10) (fragment ctl (.whilePos 101 (lowered body)) (pc+10)) :=
    code.second
  exact test.whileParts.2.2.1.first

/-- The two size parameters are proof bounds. The RAM does no
measurement pass over the records or the chart. -/
def measured (q : Request d r D c) (k pc : ℕ) :=
  packed q k (EndLeaf.fieldWidth q.base) (EndLeaf.childWidth q.base) pc

theorem measured_valid {q : Request d r D c} (k pc : ℕ)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig) :
    (measured q k pc).Valid :=
  ⟨packed_layout ..,hq,hn,EndLeaf.childWidth_iff.mp le_rfl,EndLeaf.chart full hq⟩

theorem from_input {q : Request d r D c} {k : ℕ}
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (count : s.mem 100 = (k : ℤ))
    (input : FreshInput q (EndLeaf.packed q.base) (EndLeaf.matrixBase q.base)
      (EndLeaf.destBase q.base) s.mem)
    (live : s.halted = false) (code : At P s.pc (fullImage s.pc)) :
    let J := measured q k s.pc
    ∃ τ, Coupled J P s τ ∧ Execution J P s (τ.map (project q)) ∧
      τ.map (fun x => read (15*d+r) x.state.mem) = joint q k ∧
      τ.map (fun x => flat x.state.mem) = (joint q k).map (List.flatMap vw) := by
  intro J
  have b : J.Valid := measured_valid k s.pc full hq hn
  obtain ⟨τ,a⟩ := coupled (s := s) b ⟨count,input⟩ rfl live code
  exact ⟨τ,a,a.output b.layout,a.memory b.layout⟩

#print axioms image
#print axioms fullImage
#print axioms Job.R
#print axioms Job.rate
#print axioms Job.leafTime
#print axioms Job.leafTicks
#print axioms Job.fullTicks
#print axioms Job.limit
#print axioms Job.fullTime
#print axioms Job.W
#print axioms placement
#print axioms from_input

end CVPRelease.LeafBatch
