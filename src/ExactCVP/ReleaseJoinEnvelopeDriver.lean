import ExactCVP.ReleaseJoinEnvelopeHistory

/-!
# The join contribution along original driver histories

The host supplies an entry for each request in order. The law on exits
is the stopped physical law. The remaining search is used only to identify
which supported exits can lead to the recorded replies. Its time, and the
time of any code between entries, are separate.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff cvpBits)
open GroupGate (Data Input jointProgram Joint continueWith)

variable {m n L k : ℕ} {c : Schedule} {ρ δ : ℝ} {S Z P : Program} {U F : Cost}
  {A B : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {T : ℕ → ℕ} {us : List (Coeff n)} {rs : List (Trial n)}

structure Loaded (q : Request m n) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (P : Program) (D : Data m n) (s : State) : Prop where
  matchesRequest : q.Matches A t c D
  input : Input D s.mem
  live : s.halted = false
  placed : At P s.pc (jointProgram s.pc)

/-- The same segmented return can be used at any solver observation clock. -/
theorem Request.exit {D : Data m n} {s : State} {q : Request m n}
    {μ : PMF (Flow.Exit D.Draw)}
    (support : q.Supported A t c Z T) (eq : q.Matches A t c D)
    (h : Joint D P s μ) :
    ∃ x ∈ μ.support, q.reply ∈ (continueWith D A t q.first q.second
      (DenseCoeff.interpret n Z T) x.state.mem).support := by
  have law := h.runWith A t q.first q.second (DenseCoeff.interpret n Z T)
  obtain ⟨hc,hw,hx,hy,_⟩ := eq
  unfold Supported at support
  rw [← hc,← hw,← hx,← hy,DenseCoeff.law,law,PMF.mem_support_bind_iff] at support
  exact support

/-- Every local fee works for every exit. A tuple of those exits also
witnesses all the requested optional replies from their actual memories. -/
structure Priced (qs : Fin k → Request m n) (A : Basis m n) (t : Fin m → ℚ)
    (c : Schedule) (Z : Program) (T : ℕ → ℕ) (P : Program) (D : Fin k → Data m n)
    (s : Fin k → State) (base : Fin k → ℕ) (F : Cost) (L : ℕ) : Prop where
  all : Batch D s P c F L
  pointers : ∀ i a, (D i).next a ≤ base i + gridRoom c n L ∧ ((D i).next a).size ≤ F n L
  compatible : ∃ x : ∀ i, Flow.Exit (D i).Draw,
    (∀ i, Exit (D i) P (s i) (warmFee c F P.length n L) (x i).value (x i).state (x i).ticks ∧
      (qs i).reply ∈ (continueWith (D i) A t (qs i).first (qs i).second
        (DenseCoeff.interpret n Z T) (x i).state.mem).support) ∧
    (∑ i, (x i).ticks) ≤ gridFee c F P.length n L ∧
    (∑ i, ((x i).state.time - (s i).time)) ≤ gridFee c F P.length n L ∧
    (∑ i, ((GroupGate.observe (D i).u n (x i).state).next - (D i).p)) ≤ gridRoom c n L

/-- Price any realization of the ordered calls. The number of calls and
all six signed regions are discharged by the recorded history. -/
theorem History.price (history : History g.basis t c S Z U T us rs)
    (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    (D : Fin (requests t c rs).length → Data m n)
    (s : Fin (requests t c rs).length → State) (base : Fin (requests t c rs).length → ℕ)
    (load : ∀ i, Loaded ((requests t c rs).get i) g.basis t c P (D i) (s i))
    (q : Progress D base) (width : ∀ i, (base i).size ≤ F n L) :
    Priced (requests t c rs).get g.basis t c Z T P D s base (pointerBits c F) L := by
  have event (i) := history.request (List.get_mem (requests t c rs) i)
  have ready (i) : Ready g.basis t c S U P (D i) (s i) :=
    ⟨(event i).2.2.2 (D i) (load i).matchesRequest,
      (load i).input,(load i).live,(load i).placed⟩
  have ptr := propagated h history.count ready q width
  have all := batch h ok history.count ready (fun i => (ptr i).1)
  refine ⟨all,fun i => (ptr i).2,?_⟩
  obtain ⟨μ,joint,returns⟩ := all.physical
  choose x mem answer using fun i =>
    Request.exit (event i).1 (load i).matchesRequest (joint i).1
  obtain ⟨exits,ticks,clock,growth⟩ := returns x mem
  exact ⟨x,fun i => ⟨exits i,answer i⟩,ticks,clock,growth⟩

/-- All supported histories on the large-rank branch, starting with the
original wire and allowing arbitrary results from either solver. -/
theorem original (fit : Fits c ρ δ) (hf : HasRate F 0) (P S Z : Program)
    (U : Cost) (T : ℕ → ℕ) :
    let G := pointerBits c F
    HasRate G 0 ∧ HasRate (gridFee c G P.length) (1 - gamma c + beta c) ∧
    HasRate (gridRoom c) (1 - gamma c + beta c) ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (z : Coeff n),
      let L := (cvpBits B t).length
      LinearIndependent ℚ B.col → Regime.main c n = true → z ∈ (Driver.law c S Z U T B t).support →
      ∃ g ∈ (Greedy.law B (Driver.rounds n) S U).support,
      ∃ us rs, History g.basis t c S Z U T us rs ∧
        (∃ front ∈ (FirstFold.seqP (directTurns g.basis t c us)).support,
          z = Tiny.push g.change (CleanList.choose g.basis t (front ++ 0 :: rs.map Trial.answer))) ∧
        rs.length = repetitions g.basis c ∧
        (requests t c rs).length ≤ calls c n L ∧
        ∀ (D : Fin (requests t c rs).length → Data m n)
          (s : Fin (requests t c rs).length → State) (base : Fin (requests t c rs).length → ℕ),
          (∀ i, Loaded ((requests t c rs).get i) g.basis t c P (D i) (s i)) →
          Progress D base → (∀ i, (base i).size ≤ F n L) →
          Priced (requests t c rs).get g.basis t c Z T P D s base G L := by
  have width := pointerBits_rate fit hf
  refine ⟨width,gridFee_rate fit width _,gridRoom_rate fit,?_⟩
  intro m n B t z L ind main hz
  obtain ⟨g,hg,h,us,rs,history,result⟩ := history_of_driver ind main hz
  exact ⟨g,hg,us,rs,history,result,history.length,history.count.trans (repetitions_le h c),
    history.price h (Regime.runs_iff.mp main)⟩

end CVPRelease.JoinEnvelope
