import ExactCVP.ReleaseDecode
import ExactCVP.ReleaseRobustNet
import ExactCVP.ReleaseSites

/-!
# The actual decoded SVP service used in the movement experiment

Rejection becomes the coefficient zero. A failed guest is allowed to return
other, noncanonical coefficients. No equality with the earlier syntactic
decoder on such paths is needed. All clocks here are observation bounds.
-/
namespace CVPRelease.NetCall
open CVP.Parameters CVPRelease.Flow Guest GDD.Prob
open scoped ENNReal

variable {m n u F p out d : ℕ} {S Z H : FasterSVP.RAM.Program} {ρ σ : ℝ}
    {s : FasterSVP.RAM.State}

/-- Insert the validated output conversion immediately after the vector call. -/
def pieces (S Z : FasterSVP.RAM.Program) (before after : List Sites.Part) :=
  before ++ .vector :: .host (Decode.image (Decode.entry (Sites.size S Z before) S.length)) :: after

def host (S Z : FasterSVP.RAM.Program) (before after : List Sites.Part) :=
  Sites.link S Z 0 (pieces S Z before after)

theorem site (S Z : FasterSVP.RAM.Program) (before after : List Sites.Part) :
    let pc := Sites.size S Z before
    Placed (host S Z before after) pc (Decode.code pc S) := by
  intro pc
  let tail := Decode.image (Decode.entry pc S.length)
  have a : Placed (host S Z before after) pc (Tags.callCode pc S) :=
    Sites.placed S Z before (.host tail :: after) .vector
  have b := Sites.placed S Z (before ++ [.vector]) after (.host tail)
  rw [List.append_assoc,List.singleton_append] at b
  have pos : Sites.size S Z (before ++ [.vector]) = pc + (Tags.callCode pc S).length := by
    rw [← Sites.length_link S Z 0, Sites.append,List.length_append,Sites.length_link,
      Sites.length_link,Tags.call_length]
    simp only [Sites.size,Sites.span,Nat.add_zero]
    rfl
  apply Address.placed_append a
  rw [← pos]
  exact b

def unpack {n : ℕ} (r : Option (Spec.Coeff n)) : Spec.Coeff n :=
  r.getD (fun _ => 0)

noncomputable section
def service (S : FasterSVP.RAM.Program) (T : Cost) : NetTape.Service m n :=
  fun Q => (Decode.kernel S (Spec.svpBits Q) (T n (Spec.svpBits Q).length) n).map unpack

theorem honest (hs : Spec.ExactSVP S ρ) (Q : Spec.Basis m n) (hn : 0 < n)
    (full : LinearIndependent ℚ Q.col) :
    (2:ℝ)/3 ≤ eventProb (service S (Rect.cost hs) Q) {z | Spec.Shortest Q z} := by
  have h := Decode.kernel_success hn full (Rect.query_trial Q hs hn full)
  have mass := ENNReal.toReal_mono (outerMeasure_ne_top _ _) h
  rw [service,eventProb_map]
  refine le_trans ?_ (eventProb_mono _ (fun r hr => ?_) :
    eventProb _ {r | ∃ z, r = some z ∧ Spec.Shortest Q z} ≤ _)
  · simpa only [eventProb,ENNReal.toReal_div,ENNReal.toReal_ofNat] using mass
  · obtain ⟨z,rfl,best⟩ := hr
    exact best

theorem independent (hs : Spec.ExactSVP S ρ) (hs' : Spec.ExactSVP S σ)
    (Q : Spec.Basis m n) (hn : 0 < n) (full : LinearIndependent ℚ Q.col) :
    service S (Rect.cost hs) Q = service S (Rect.cost hs') Q := by
  have eq : Rect.states S (Rect.cost hs) Q = Rect.states S (Rect.cost hs') Q := by
    rcases le_total (Rect.cost hs n (Spec.svpBits Q).length)
        (Rect.cost hs' n (Spec.svpBits Q).length) with le|le
    · exact (Rect.states_later Q hs hn full (Nat.succ_le_succ le)).symm
    · exact Rect.states_later Q hs' hn full (Nat.succ_le_succ le)
  unfold service Decode.kernel
  unfold Rect.states at eq
  rw [eq]

/-- The real machine produces the exact service law and the same run
pays for parsing, guest cleanup and arbitrary guest data. -/
theorem physical (hs : Spec.ExactSVP S ρ) (Q : Spec.Basis m n)
    (full : LinearIndependent ℚ Q.col) (pl : Placed H s.pc (Decode.code s.pc S))
    (st : Decode.Start F p out d n s (Spec.svpBits Q)) :
    let x := Spec.svpBits Q
    let b := Rect.cost hs n x.length
    ∃ μ, Decode.Run H S F p out d n s x b μ ∧
      (μ.map (Decode.readExit n d)).map (fun y => unpack y.value) = service S (Rect.cost hs) Q ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success Q d y} := by
  intro x b
  obtain ⟨μ,run,ok⟩ := Decode.svp_trial full (Rect.query_trial Q hs st.pos full) pl st
  refine ⟨μ,run,?_,ok⟩
  rw [service,← run.asSegment.2]
  simp only [PMF.map_comp,Function.comp_def]

/-- This is the distribution of the *decoded* reply, including rejection.
The final matrix multiplication represented by 'finish' remains a host
computation outside the physical interval certified here. -/
theorem issued (hs : Spec.ExactSVP S ρ) (A : Spec.Basis m n)
    (full : LinearIndependent ℚ A.col)
    {bits : NetTape.Tape n u} {c : NetTape.Call m n}
    (request : NetTape.prepare A u bits = .ask c)
    (pl : Placed H s.pc (Decode.code s.pc S))
    (st : Decode.Start F p out d n s (Spec.svpBits c.query)) :
    let x := Spec.svpBits c.query
    let b := Rect.cost hs n x.length
    ∃ μ, Decode.Run H S F p out d n s x b μ ∧
      (μ.map (Decode.readExit n d)).map (fun y => c.decode (unpack y.value)) =
        NetTape.answer (service S (Rect.cost hs)) (.ask c) ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success c.query d y} := by
  have legal := (NetTape.prepare_legal A full request).2.1
  obtain ⟨μ,h,law,ok⟩ := physical hs c.query legal pl st
  refine ⟨μ,h,?_,ok⟩
  change _ = (service S (Rect.cost hs) c.query).map c.decode
  rw [← law]
  simp only [PMF.map_comp,Function.comp_def]

end
end CVPRelease.NetCall
