import ExactCVP.ReleaseTags
import ExactCVP.ReleaseRepeat
import ExactCVP.ReleaseTranscript

/-!
# Relocating external calls in a single host instruction list

A host fragment already has its absolute jump targets. The two service
sites generate their own branches and return to the next fragment. Only
code and its integer lengths are inspected by the linker.
-/
namespace CVPRelease.Sites
open Guest CVPRelease.Flow
open scoped ENNReal

inductive Part where
  | host (body : FasterSVP.RAM.Program)
  | vector
  | vote

variable (S Z : FasterSVP.RAM.Program)

def render (pc : ℕ) : Part → FasterSVP.RAM.Program
  | .host body => body
  | .vector => Tags.callCode pc S
  | .vote => Repeat.code pc Z

def span : Part → ℕ
  | .host body => body.length
  | .vector => 70 + 16*S.length
  | .vote => 56 + 16*Z.length

def size : List Part → ℕ
  | [] => 0
  | a :: xs => span S Z a + size xs

def link (pc : ℕ) : List Part → FasterSVP.RAM.Program
  | [] => []
  | a :: xs => render S Z pc a ++ link (pc + span S Z a) xs

theorem length_render (pc : ℕ) (a : Part) :
    (render S Z pc a).length = span S Z a := by
  cases a with
  | host => rfl
  | vector => exact Tags.call_length ..
  | vote => simp only [render,span,Repeat.size,BoolCall.size]; omega

theorem length_link (pc : ℕ) (pieces : List Part) :
    (link S Z pc pieces).length = size S Z pieces := by
  induction pieces generalizing pc with
  | nil => rfl
  | cons a xs ih =>
    simp only [link,List.length_append,length_render,ih,size]

theorem append (pc : ℕ) (before after : List Part) :
    link S Z pc (before ++ after) =
      link S Z pc before ++ link S Z (pc + size S Z before) after := by
  induction before generalizing pc with
  | nil => simp [link,size]
  | cons a xs ih =>
    simp only [List.cons_append,link,ih,List.append_assoc,size,Nat.add_assoc]

theorem placed (before after : List Part) (a : Part) :
    Placed (link S Z 0 (before ++ a :: after)) (size S Z before)
      (render S Z (size S Z before) a) := by
  rw [append, Nat.zero_add, link]
  apply Compile.placed_left (d := link S Z (size S Z before + span S Z a) after)
  intro i hi
  rw [List.getElem?_append_right (by rw [length_link]; omega), length_link, Nat.add_sub_cancel_left]

/-- The concrete vector program is present inside the input and output code. -/
theorem vector_body (before after : List Part) :
    let pc := size S Z before
    Placed (link S Z 0 (before ++ .vector :: after)) (pc+17) (Compile.program (pc+17) S) := by
  have a := (Tags.parts (show Placed _ _ (Tags.callCode _ S) from placed S Z before after .vector)).1
  unfold VectorCall.code at a
  have b := Compile.placed_right (Compile.placed_right a)
  rw [show VectorCall.setup.length = 2 from rfl,
      show (Install.code (size S Z before + 2)).length = 15 from rfl,
      Nat.add_assoc] at b
  exact (Export.linked_parts b).1

/-- The single static decision call sits in the counted back-edge loop. -/
theorem vote_body (before after : List Part) :
    let pc := Repeat.callPC (size S Z before)
    Placed (link S Z 0 (before ++ .vote :: after)) (pc+15) (Compile.program (pc+15) Z) := by
  have a := placed S Z before after .vote
  have b := (Repeat.layout (show Placed _ _ (Repeat.code _ Z) from a)).guestAt
  unfold BoolCall.code at b
  have d := Compile.placed_right (Compile.placed_left b)
  rw [show (Install.code (Repeat.callPC (size S Z before))).length = 15 from rfl] at d
  exact d

theorem vector {ρ : ℝ} (hs : Spec.ExactSVP S ρ) :
    ∃ T, CVP.Parameters.HasRate T ρ ∧
      ∀ (m n : ℕ) (A : Spec.Basis m n), 0 < n → LinearIndependent ℚ A.col →
      ∀ (before after : List Part) (s : FasterSVP.RAM.State) (F p out : ℕ),
        s.pc = size S Z before → VectorCall.Start F p out s (Spec.svpBits A) →
        ∃ μ, Tags.Run (link S Z 0 (before ++ .vector :: after)) S F p out s
            (Spec.svpBits A) (T n (Spec.svpBits A).length) μ ∧
          (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | ∃ z, Spec.Shortest A z ∧
            Tags.Ready out y.state.mem (CVPBase.Encoding.encode (List.ofFn z))} := by
  obtain ⟨T,rate,solve⟩ := Tags.svp hs
  refine ⟨T,rate,?_⟩
  intro m n A hn hA before after s F p out pc st
  exact solve m n A hn hA _ s F p out (pc.symm ▸ placed S Z before after .vector) st

theorem vote {T : ℕ → ℕ} (hz : Signed.Calls Z T) {P : ℕ} (q : Walk.Query P)
    (legal : Walk.Valid q) (k : ℕ) (before after : List Part)
    {s : FasterSVP.RAM.State} {F p : ℕ} (pc : s.pc = size S Z before)
    (st : Repeat.Start F p (Vote.repetitions k) s (Signed.wire q)) :
    let H := link S Z 0 (before ++ .vote :: after)
    ∃ b μ, (b = true ↔ Walk.Yes q) ∧ Repeat.Boosted H Z F p k s (Signed.wire q) (T P) b μ ∧
      μ.map Exit.value = Signed.oracle Z T P k q := by
  intro H
  obtain ⟨b,truth,sol⟩ := hz P q legal
  have pl : Placed H s.pc (Repeat.code s.pc Z) := by
    rw [pc]
    exact placed S Z before after .vote
  obtain ⟨μ,r⟩ := Repeat.boosted pl st sol.trial
  exact ⟨b,μ,truth,r,r.run.law⟩

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

/-- Uniformly for each possible signed-block transcript, run the requested
majority query at that actual call site. This certifies individual transitions.
Construction of the host transitions *between* adaptive calls is separate. -/
theorem batch {δ : ℝ} (hz : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K*(P:ℝ)^((3:ℝ)-δ)) ∧
      ∀ {N : ℕ} (hN : 0 < N) (A B C : Edge N),
        let h := height (encode A B C)
        let P := padSize N h
        let k := Signed.precision h
        ∀ u ∈ (Transcript.joint Z T hN A B C).support, ∀ x ∈ u.batches,
          ∀ (before after : List Part) (s : FasterSVP.RAM.State) (F p : ℕ),
            s.pc = size S Z before →
            Repeat.Start F p (Vote.repetitions k) s (Signed.wire x.query) →
            let H := link S Z 0 (before ++ .vote :: after)
            ∃ b μ, (b = true ↔ Walk.Yes x.query) ∧
              Repeat.Boosted H Z F p k s (Signed.wire x.query) (T P) b μ ∧
              μ.map Exit.value = Signed.oracle Z T P k x.query := by
  obtain ⟨T,K,pos,rate,calls,all⟩ := Transcript.triangle_joint hz
  refine ⟨T,K,pos,rate,?_⟩
  intro N hN A B C h P k u hu x hx before after s F p pc st
  have legal := (((all hN A B C).2.2 u hu).batch x hx).1
  exact vote S Z calls x.query legal k before after pc st

end CVPRelease.Sites
