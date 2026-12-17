import ExactCVP.ReleaseAuxFinishFrame

/-! A uniform width for every supported list, from the sample width and
the integer averaging invariant. The tape is used only for the law. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open CVP CVP.IntegerAveraging
open Front (Bits)
open GDD.Prob (iidList)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m l B W k w R rep : ℕ} {D : Problem m l}
    {sample : Bits B → Coeff l} {xs : List (Coeff l)}

noncomputable def rawLaw (k w R : ℕ) (sample : Bits B → Coeff l) :=
  (Poisson.uniform (TableRows.Tape l k w B R)).map
    (TableRows.raw (TableRows.standardOrder l) k w R sample)

noncomputable def buildLaw (D : Problem m l) (k w rep : ℕ) (sample : Bits B → Coeff l) :=
  (Poisson.uniform (TableRows.Tape l k w B (Cover.repetitions l w rep))).map
    (TableRows.buildAt D.A D.t D.qSq D.c.n₀ k w rep sample)

theorem raw_eq (k w R : ℕ) (sample : Bits B → Coeff l) :
    rawLaw k w R sample = (iidList (ProjectForest.one k w sample) R).map List.flatten :=
  ProjectForest.raw k w R sample

theorem build_eq (h : R = Cover.repetitions l w rep) :
    (rawLaw k w R sample).map D.select = buildLaw D k w rep sample := by
  rw [h, raw_eq, PMF.map_comp, buildLaw,
    ProjectForest.build D.A D.t D.qSq D.c.n₀ k w rep sample]
  rfl

/-- A canonical bound, with no sampling or enumeration by the RAM. -/
noncomputable def sampleWidth (sample : Bits B → Coeff l) : ℕ :=
  Finset.univ.sup fun seed => Finset.univ.sup fun j => bits (sample seed j)

theorem sample_fit (sample : Bits B → Coeff l) (seed : Bits B) :
    Edge.Fits (sampleWidth sample) (sample seed) := by
  intro j
  exact (Finset.le_sup (f := fun i => bits (sample seed i)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun t => Finset.univ.sup fun i => bits (sample t i)) (Finset.mem_univ seed))

/-- Every supported occurrence, including repetitions, admits this
magnitude bound. This also works for the zero-bit sample. -/
theorem supported_roots (hs : ∀ seed, Edge.Fits W (sample seed))
    (mem : xs ∈ (rawLaw k w R sample).support) :
    ∀ x ∈ xs, ∀ j, (x j).natAbs.size ≤ W := by
  obtain ⟨tape,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  intro x hx
  exact (ForestBound.raw (TableRows.standardOrder l) k w R (sample := sample)
    (W := W) (fun seed => ForestBound.fits_iff_size.mpr (hs seed)) tape x hx).size

def commonWidth (D : Problem m l) (W : ℕ) := max (D.width []) W

theorem width_of_roots (D : Problem m l) (root : ∀ x ∈ xs, ∀ i, (x i).natAbs.size ≤ W) :
    D.width xs ≤ commonWidth D W := by
  have data := TabSelect.bounds_data D.c D.X D.y ([] : List (Coeff l))
  apply TabSelect.dataWidth_le_iff.mpr
  exact ⟨fun i j => (data.matrix i j).trans (le_max_left ..),
    fun i => (data.target i).trans (le_max_left ..),
    fun i j => (root _ (List.get_mem xs i) j).trans (le_max_right ..),
    data.rank.trans (le_max_left ..),data.scale.trans (le_max_left ..),
    data.numerator.trans (le_max_left ..),data.denominator.trans (le_max_left ..)⟩

theorem supported_width (D : Problem m l) (hs : ∀ seed, Edge.Fits W (sample seed))
    (mem : xs ∈ (rawLaw k w R sample).support) : D.width xs ≤ commonWidth D W :=
  width_of_roots D (supported_roots hs mem)

section Map
variable {α β : Type} {P : Program} {s : State} {A C : ℕ}
    {μ : PMF (Exit α)} {p : PMF α} {before : α → State → Prop}

/-- A deterministic continuation of a variable-length execution. This
version records the parent exit and exact added ticks as well as the
pushed-forward law. -/
theorem continue_stage (prev : Stage P s A p before μ) (f : α → β)
    (post : β → State → Prop) (link : Exit α → Exit β → Prop)
    (act : ∀ x ∈ μ.support, before x.value x.state →
      ∃ z j, j ≤ C ∧ run P j x.state = PMF.pure z ∧ z.time ≤ x.state.time+C ∧
        post (f x.value) z ∧ link x ⟨f x.value,z,x.ticks+j⟩) :
    ∃ ν, Stage P s (A+C) (p.map f) post ν ∧
      (∀ y ∈ ν.support, ∃ x ∈ μ.support, link x y) ∧
      ∀ (γ : Type) (read : Exit β → γ) (g : α → γ),
        (∀ x ∈ μ.support, ∀ y, link x y → read y = g x.value) → ν.map read = p.map g := by
  let R' (x : Exit α) (u : State × ℕ) :=
    u.2 ≤ C ∧ run P u.2 x.state = PMF.pure u.1 ∧ u.1.time ≤ x.state.time+C ∧
      post (f x.value) u.1 ∧ link x ⟨f x.value,u.1,x.ticks+u.2⟩
  obtain ⟨h,ok⟩ := Adaptive.select_on μ R' (by
    intro x hx
    obtain ⟨z,j,done⟩ := act x hx (prev.post x hx).1
    exact ⟨(z,j),done⟩)
  let k (x : Exit α) : Exit β := ⟨f x.value,(h x).1,x.ticks+(h x).2⟩
  have linked (x : Exit α) (hx : x ∈ μ.support) : link x (k x) := (ok x hx).2.2.2.2
  refine ⟨μ.map k, ⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact Nat.add_le_add (prev.segment.bounded x hx) (ok x hx).1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change (h x).1 ∈ (run P (x.ticks+(h x).2) s).support
    rw [LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨x.state,prev.segment.physical x hx,by rw [(ok x hx).2.1]; simp⟩
  · intro n hn
    rw [prev.segment.resume n (by omega),PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro x hx
    have := prev.segment.bounded x hx
    have := (ok x hx).1
    change run P (n-x.ticks) x.state = run P (n-(x.ticks+(h x).2)) (h x).1
    conv_lhs =>
      rw [← Nat.add_sub_of_le (show (h x).2 ≤ n-x.ticks by omega),
        LinftySVP.Algorithm.run_add,(ok x hx).2.1,PMF.pure_bind]
    rw [Nat.sub_sub]
  · rw [← prev.law,PMF.map_comp,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨(ok x hx).2.2.2.1, ((ok x hx).2.2.1.trans
      (Nat.add_le_add_right (prev.post x hx).2 _)).trans_eq (Nat.add_assoc ..)⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨x,hx,linked x hx⟩
  · intro γ read g agree
    rw [← prev.law,PMF.map_comp,PMF.map_comp,PMF.map,PMF.map]
    exact CVPRelease.Flow.bind_on fun x hx => congrArg PMF.pure (agree x hx _ (linked x hx))

end Map

#print axioms raw_eq
#print axioms build_eq
#print axioms supported_roots
#print axioms supported_width
#print axioms continue_stage
end CVPRelease.AuxFinish
