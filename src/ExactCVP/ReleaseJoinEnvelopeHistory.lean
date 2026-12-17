import ExactCVP.ReleaseJoinEnvelopeWalk

/-!
# From the driver's output support to a complete chronological history

The filtered pairs retain their multiplicity and order. The support
witness includes the losing trials and both absent and present replies.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost cold)
open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff cvpBits)
open FirstFold (seqP)

variable {m n : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {S Z : Program} {U : Cost} {T : ℕ → ℕ} {us : List (Coeff n)}
  {rs : List (Trial n)} {z : Coeff n}

theorem sequence_cons {α : Type} {p : PMF α} {ps : List (PMF α)} {zs : List α} :
    zs ∈ (seqP (p::ps)).support ↔
      ∃ x ∈ p.support, ∃ xs ∈ (seqP ps).support, zs = x::xs := by
  simp only [seqP,PMF.mem_support_bind_iff,PMF.mem_support_pure_iff]

theorem sequence_split {α : Type} (ps qs : List (PMF α)) {zs : List α}
    (h : zs ∈ (seqP (ps ++ qs)).support) :
    ∃ xs ∈ (seqP ps).support, ∃ ys ∈ (seqP qs).support, zs = xs ++ ys := by
  induction ps generalizing zs with
  | nil => exact ⟨[],(PMF.mem_support_pure_iff ..).mpr rfl,zs,h,rfl⟩
  | cons p ps ih =>
    obtain ⟨x,hx,tail,ht,rfl⟩ := sequence_cons.mp h
    obtain ⟨xs,hxs,ys,hys,rfl⟩ := ih ht
    exact ⟨x::xs, sequence_cons.mpr ⟨x,hx,xs,hxs,rfl⟩,ys,hys,rfl⟩

theorem trial_sequence {ps : List (ℚ × ℚ)} {zs : List (Coeff n)}
    (sub : ∀ p ∈ ps, p ∈ pairs A c)
    (h : zs ∈ (seqP (ps.map (action A t c us Z T))).support) :
    ∃ rs : List (Trial n), rs.map Trial.scales = ps ∧ rs.map Trial.answer = zs ∧
      ∀ r ∈ rs, r.Valid A t c us Z T := by
  induction ps generalizing zs with
  | nil =>
    have empty : zs = [] := (PMF.mem_support_pure_iff ..).mp h
    exact ⟨[],rfl,empty.symm,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,hx,xs,hxs,rfl⟩ := sequence_cons.mp h
    obtain ⟨r,hr,ans,v⟩ := trial_of_action (sub p List.mem_cons_self) hx
    obtain ⟨rs,eq,answers,valid⟩ := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi)) hxs
    exact ⟨r::rs,by rw [List.map_cons,hr,eq],by rw [List.map_cons,ans,answers],
      List.forall_mem_cons.mpr ⟨v,valid⟩⟩

/-- The single movement draw is shared by every hot repetition. -/
structure History (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (S Z : Program) (U : Cost) (T : ℕ → ℕ) (us : List (Coeff n)) (rs : List (Trial n)) : Prop where
  movement : us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support
  chronological : rs.map Trial.scales = pairs A c
  valid : ∀ r ∈ rs, r.Valid A t c us Z T

def requests (t : Fin m → ℚ) (c : Schedule) (rs : List (Trial n)) :=
  rs.flatMap (Trial.requests t c)

theorem History.length (h : History A t c S Z U T us rs) : rs.length = repetitions A c :=
  (List.length_map _).symm.trans
    ((congrArg List.length h.chronological).trans (pairs_length A c))

theorem requests_le (rs : List (Trial n)) (t : Fin m → ℚ) (c : Schedule) :
    (requests t c rs).length ≤ 2 * rs.length := by
  unfold requests
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Trial.requests]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem History.count (h : History A t c S Z U T us rs) :
    (requests t c rs).length ≤ 2 * repetitions A c := by
  rw [← h.length]
  exact requests_le ..

theorem History.request (h : History A t c S Z U T us rs) {q : Request m n}
    (hq : q ∈ requests t c rs) :
    q.Supported A t c Z T ∧ 0 < q.xs.length ∧ 0 < q.ys.length ∧
    ∀ D, q.Matches A t c D → WarmInput A t c S U D := by
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hq
  exact (h.valid r hr).request h.movement mem

noncomputable def directTurns (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) :=
  (GridSolve.positions A (cold c n)).map (GridOrder.directLaw A t c us)

/-- Recover all arguments of the repeated trials before the final choice. -/
theorem history_of_walk
    (path : us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support)
    (hz : z ∈ (GridSolve.walk A t RecPlan.fair c us (GridSolve.search A t c Z T)).support) :
    ∃ rs, History A t c S Z U T us rs ∧
      ∃ front ∈ (seqP (directTurns A t c us)).support,
        z = CleanList.choose A t (front ++ 0 :: rs.map Trial.answer) := by
  rw [walk_eq,PMF.mem_support_map_iff] at hz
  obtain ⟨zs,hzs,rfl⟩ := hz
  obtain ⟨front,hf,tail,ht,rfl⟩ := sequence_split _ _ hzs
  obtain ⟨zero,hzero,ys,hy,rfl⟩ := sequence_cons.mp ht
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hzero
  rw [← map_pairs] at hy
  obtain ⟨rs,eq,rfl,valid⟩ := trial_sequence (fun _ h => h) hy
  exact ⟨rs,⟨path,eq,valid⟩,front,hf,rfl⟩

/-- The original length and every decoded law are kept unchanged, including
when a losing trial returned an incorrect coefficient. -/
theorem history_of_driver (ind : LinearIndependent ℚ B.col) (main : Regime.main c n = true)
    (hz : z ∈ (Driver.law c S Z U T B t).support) :
    ∃ g ∈ (Greedy.law B (Driver.rounds n) S U).support,
      InputBounds.Bounds B t S U g (cvpBits B t).length ∧
      ∃ us rs, History g.basis t c S Z U T us rs ∧
        ∃ front ∈ (seqP (directTurns g.basis t c us)).support,
          z = Tiny.push g.change (CleanList.choose g.basis t (front ++ 0 :: rs.map Trial.answer)) := by
  obtain ⟨g,hg,bounds,hz⟩ := InputBounds.driver_support ind t hz
  rw [Services.main_eq t g main,PMF.mem_support_map_iff] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [Prepared.law,GridSolve.program] at hy
  obtain ⟨us,path,walk⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨rs,h,front,hf,e⟩ := history_of_walk (Z := Z) (T := T) path walk
  exact ⟨g,hg,bounds,us,rs,h,front,hf,congrArg (Tiny.push g.change) e⟩

end CVPRelease.JoinEnvelope
