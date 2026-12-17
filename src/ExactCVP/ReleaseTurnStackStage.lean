import ExactCVP.ReleaseTurnStackBridge

/-! # Exact composition around an arbitrary charged stochastic stage -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)


def code (body : Text) (pc : ℕ) : Program := fragment ctl (lowered body) pc
def finish (body : Text) (pc : ℕ) := pc + (lowered body).size

def wrap (pre : Ops) (body : Text) (post : Ops) : Text :=
  .seq (block pre) (.seq body (block post))

theorem wrap_size (pre post : Ops) (body : Text) :
    (lowered (wrap pre body post)).size = pre.length + ((lowered body).size + post.length) := by
  change (lowered (block pre)).size + ((lowered body).size + (lowered (block post)).size) = _
  rw [size, size]

theorem wrap_finish (pre post : Ops) (body : Text) (pc : ℕ) :
    finish (wrap pre body post) pc = finish body (pc + pre.length) + post.length := by
  simp only [finish, wrap_size, Nat.add_assoc]

theorem installed (before after : Program) (body : Text) :
    At (before ++ code body before.length ++ after) before.length (code body before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable {P : Program} {s a b : State} {pre post : Ops} {body : Text} {pc : ℕ}

theorem split_site (here : At P pc (code (wrap pre body post) pc)) :
    Guest.Placed P pc (image pre) ∧
    At P (pc+pre.length) (code body (pc+pre.length)) ∧
    Guest.Placed P (finish body (pc+pre.length)) (image post) := by
  unfold code wrap at here
  have one := here.first
  have two := here.second.first
  have three := here.second.second
  rw [fixed] at one
  rw [size] at two
  rw [fixed, size] at three
  exact ⟨one, two, three⟩

variable {α : Type} {B C D U V : ℕ} {E L : Finset ℕ}
    {p : PMF α} {G R : α → State → Prop} {μ ν : PMF (Exit α)}

theorem post_of_stage (h : Stage P s B p G μ) (impl : ∀ x t, G x t → R x t) :
    Stage P s B p R μ :=
  ⟨h.segment, h.law, fun z hz => ⟨impl _ _ (h.post z hz).1, (h.post z hz).2⟩⟩

theorem Paid.segment (h : Paid P post D V L s b) (x : α) :
    Segment P s (cost D V post.length) (PMF.pure ⟨x, b, post.length⟩) := by
  have g := (Flow.at_entry P b x).prepend h.run_eq
  rw [PMF.pure_map] at g
  exact g.weaken (by simp only [Nat.add_zero, cost]; exact Nat.le_mul_of_pos_left _ (by omega))

/-- The suffix starts at the particular exit state paired with the value.
The tick identity retains both fixed costs and the guest's variable duration. -/
theorem splice (first : Paid P pre C U E s a) (guest : Stage P a B p G μ)
    (last : ∀ z ∈ μ.support, G z.value z.state →
      ∃ t, Paid P post D V L z.state t ∧ R z.value t) :
    ∃ ν, Stage P s (cost C U pre.length + (B + cost D V post.length)) p R ν ∧
      ∀ e ∈ ν.support, ∃ z ∈ μ.support, e.value = z.value ∧
        e.ticks = pre.length + (z.ticks + post.length) ∧ Paid P post D V L z.state e.state := by
  obtain ⟨f, ok⟩ := Adaptive.select_on μ
    (fun z t => Paid P post D V L z.state t ∧ R z.value t)
    (fun z hz => last z hz (guest.post z hz).1)
  let next := fun z : Exit α => PMF.pure (Exit.mk z.value (f z) post.length)
  have both := guest.segment.seq (ν := next) (fun z hz => (ok z hz).1.segment _)
  let out := (Flow.sequence μ next).map (Exit.after pre.length)
  have parts (e : Exit α) (he : e ∈ out.support) :
      ∃ z ∈ μ.support, e = ⟨z.value, f z, pre.length + (z.ticks + post.length)⟩ := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    exact ⟨z, hz, rfl⟩
  refine ⟨out, ⟨(both.prepend first.run_eq).weaken (Nat.add_le_add_right
    (by unfold cost; exact Nat.le_mul_of_pos_left _ (by omega)) _), ?_, ?_⟩, ?_⟩
  · unfold out
    rw [PMF.map_comp]
    change (Flow.sequence μ next).map Exit.value = p
    rw [Flow.marginal, ← guest.law]
    change _ = μ.bind (fun x => PMF.pure x.value)
    exact Flow.bind_on fun _ _ => PMF.pure_map ..
  · intro e he
    obtain ⟨z, hz, rfl⟩ := parts e he
    refine ⟨(ok z hz).2, ?_⟩
    change (f z).time ≤ _
    have h₁ := first.time
    have h₂ := (guest.post z hz).2
    have h₃ := (ok z hz).1.time
    omega
  · intro e he
    obtain ⟨z, hz, rfl⟩ := parts e he
    exact ⟨z, hz, rfl, rfl, (ok z hz).1⟩

/-- Finite branching of the physical machine suffices for a uniform bound
over all return pointers. This uses no assumption on the logical marginal. -/
theorem run_finite (P : Program) (s : State) (k : ℕ) : (run P k s).support.Finite := by
  induction k generalizing s with
  | zero => exact (PMF.support_pure s) ▸ Set.finite_singleton s
  | succ k ih =>
    have step : (LinftySVP.Algorithm.step P s).support.Finite := by
      unfold LinftySVP.Algorithm.step FasterSVP.RAM.step
      split
      · rw [PMF.support_pure]; exact Set.finite_singleton _
      · split
        · rw [PMF.support_pure]; exact Set.finite_singleton _
        · rw [PMF.support_pure]; exact Set.finite_singleton _
        · rw [PMF.support_map]; exact (Set.toFinite _).image _
        · rw [PMF.support_pure]; exact Set.finite_singleton _
    change ((LinftySVP.Algorithm.step P s).bind (run P k)).support.Finite
    rw [PMF.support_bind]
    exact step.biUnion (fun t _ => ih t)

noncomputable def returnWidth (μ : PMF (Exit α)) :=
  sSup ((fun e : Exit α => bits (e.state.mem 225)) '' μ.support)

theorem returnWidth_le (le : ∀ e ∈ μ.support, bits (e.state.mem 225) ≤ U) :
    returnWidth μ ≤ U := by
  obtain ⟨z, hz⟩ := μ.support_nonempty
  unfold returnWidth
  refine csSup_le ⟨_, z, hz, rfl⟩ ?_
  rintro _ ⟨e, he, rfl⟩
  exact le e he

theorem fits_returns (seg : Segment P s B μ) (e : Exit α) (he : e ∈ μ.support) :
    bits (e.state.mem 225) ≤ returnWidth μ := by
  have finite : (Exit.state '' μ.support).Finite := by
    apply ((Set.finite_Iic B).biUnion (fun k _ => run_finite P s k)).subset
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_biUnion (seg.bounded z hz) (seg.physical z hz)
  have vals := finite.image (fun z => bits (z.mem 225))
  rw [Set.image_image] at vals
  exact le_csSup vals.bddAbove ⟨e, he, rfl⟩

#print axioms wrap
#print axioms code
#print axioms split_site
#print axioms splice
#print axioms fits_returns

end CVPRelease.TurnStack
