import ExactCVP.ReleaseJoinEnvelopeRate

/-!
# Both orientations from the supported warm lists

The public length is the original CVP wire length, before the greedy
change of basis. The generic list cap works even without a regime test.
On the driver's large-rank branch the supported forest and movement
estimates also discharge the pointwise signed hypotheses.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma cold hot table)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open GroupGate (Data Input jointProgram)
open Spec (Basis Coeff cvpBits)
open InputBounds (W)
open LinkRate (length_rate scale_rate)

variable {m n L : ℕ} {c : Schedule} {ρ δ : ℝ} {S P : Program} {U F : Cost}
  {A B : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {D : Data m n} {s : State}

/-- The check is performed on all list results, even if no good event occurs. -/
theorem warm_length {u v : ℚ} {us xs : List (Coeff n)}
    (got : xs ∈ (Warm.make A u v us RecPlan.fair c t).support) (L : ℕ) :
    xs.length ≤ warmSize c n L := by
  rw [Warm.make, ListProgram.given, PMF.monad_map_eq_map] at got
  obtain ⟨rs,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp got
  exact (ListProgram.cap A t v (ActualTags.tolerance c n u) (hot c n) (table n) 4 (us,rs)).1

/-- Either order of the same two list outputs, with the actual target placement. -/
def Order (A : Basis m n) (t : Fin m → ℚ) (D : Data m n) (xs ys : List (Coeff n)) : Prop :=
  (D.xs = xs ∧ D.ys = ys ∧ D.C = Twice.prepare A t t 0) ∨
  (D.xs = ys ∧ D.ys = xs ∧ D.C = Twice.prepare A t 0 t)

/-- A possible input to the dense code. We allow every tag and both
orientations without requiring the caller's length-product test. -/
structure WarmInput (A : Basis m n) (t : Fin m → ℚ) (c : Schedule) (S : Program)
    (U : Cost) (D : Data m n) : Prop where
  schedule : D.c = c
  source : ∃ us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support,
    ∃ u ∈ GridSolve.positions A (cold c n), ∃ v ∈ GridSolve.positions A (hot c n),
    ∃ w : Fin n → Bool, D.shift = ActualTags.bitLift w ∧
      ∃ xs ∈ (Warm.make A u v us RecPlan.fair c (ActualTags.queries A t w).1).support,
      ∃ ys ∈ (Warm.make A u v us RecPlan.fair c (ActualTags.queries A t w).2).support,
      Order A t D xs ys

theorem WarmInput.lengths (d : WarmInput A t c S U D) (L : ℕ) :
    D.u ≤ warmSize c n L ∧ D.v ≤ warmSize c n L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,_,hy,order⟩ := d.source
  have x := warm_length hx L
  have y := warm_length hy L
  unfold Data.u Data.v
  rcases order with ⟨x',y',_⟩ | ⟨x',y',_⟩ <;> rw [x',y']
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

/-- Uniform coefficient bound for a single supported list. No SVP
success assumption or bound on the supplied solver clock is needed. -/
theorem warm_coefficients (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    {us xs : List (Coeff n)} {u v : ℚ} {y : Fin m → ℚ}
    (path : us ∈ (ForestInput.moving g.basis RecPlan.fair (NetCall.service S U) c 4).support)
    (vpos : v ∈ GridSolve.positions g.basis (hot c n))
    (target : InputBounds.Target g.basis y L)
    (got : xs ∈ (Warm.make g.basis u v us RecPlan.fair c y).support) :
    ∀ x ∈ xs, Twice.Fits (ResultBits.base L) x := by
  have fields := ResultBits.scalar_inputs h
  have lists := AllLists.lists ok fields.independent fields.matrix target.fields vpos
    (fields.grid v (List.mem_filter.mp vpos).1) fields.wire path got
  have le := ResultBits.walk_width h
  unfold ChoiceBounds.width at le
  intro x hx i
  exact ((lists.2.2.2.1 x hx).size i).trans (by omega)

/-- The list coefficients, one-bit shift and the cleared rectangle are
all bounded before looking at the draw or at any output of GroupBuild. -/
def signed : Cost := fun _ L => ResultBits.base L + 1 + 2 * W L

theorem signed_rate : HasRate signed 0 :=
  (ResultBits.base_rate.add CVP.Parameters.constant_one).add (scale_rate 2 InputBounds.W_rate)

theorem WarmInput.incoming (d : WarmInput g.basis t c S U D)
    (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n) : Incoming D (signed n L) := by
  obtain ⟨us,path,u,_,v,vpos,w,shift,xs,hx,ys,hy,order⟩ := d.source
  have left := warm_coefficients h ok path vpos (h.targets.warm w).1 hx
  have right := warm_coefficients h ok path vpos (h.targets.warm w).2 hy
  have hxy : (∀ x ∈ D.xs, Twice.Fits (ResultBits.base L) x) ∧
      (∀ y ∈ D.ys, Twice.Fits (ResultBits.base L) y) ∧
      D.C.Bounded (2 * (cvpBits g.basis t).length) := by
    rcases order with ⟨a,b,f⟩ | ⟨a,b,f⟩ <;> rw [a,b,f]
    · exact ⟨left,right,Twice.prepare_size _ (Twice.Placement.left t)⟩
    · exact ⟨right,left,Twice.prepare_size _ (Twice.Placement.right t)⟩
  have hlen := h.targets.direct.length
  have clear : 2 * (cvpBits g.basis t).length ≤ signed n L := by unfold signed; omega
  have rows : ResultBits.base L ≤ signed n L := by unfold signed; omega
  exact incoming_of_entries (fun x hx i => (hxy.1 x hx i).trans rows)
    (fun y hy i => (hxy.2.1 y hy i).trans rows)
    (by rw [shift]; exact OrientWidth.bitLift_bits (by unfold signed; omega) w)
    (fun i j => (hxy.2.2.matrix i j).trans clear)
    (fun i => (hxy.2.2.first i).trans clear) (fun i => (hxy.2.2.second i).trans clear)

def warmFee (c : Schedule) (F : Cost) (len : ℕ) : Cost :=
  fee c (fun _ L => L) F signed (warmSize c) len

def warmRoom (c : Schedule) : Cost := room c (fun _ L => L) (warmSize c)

theorem warmFee_rate (fit : Fits c ρ δ) (hf : HasRate F 0) (len : ℕ) :
    HasRate (warmFee c F len) (1 - gamma c) :=
  fee_rate fit length_rate hf signed_rate (warmSize_rate fit) le_rfl len

theorem warmRoom_rate (fit : Fits c ρ δ) : HasRate (warmRoom c) (1 - gamma c) :=
  room_rate fit length_rate (warmSize_rate fit) le_rfl

theorem WarmInput.allocation (d : WarmInput g.basis t c S U D)
    (h : InputBounds.Bounds B t S U g L) (pos : 0 < D.u) (a : D.Draw) :
    D.next a ≤ D.p + warmRoom c n L :=
  room_le (M := fun _ L => L) d.schedule pos h.original.rows
    (d.lengths L).1 (d.lengths L).2 a

theorem WarmInput.cost (d : WarmInput g.basis t c S U D)
    (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    (input : Input D s.mem) (ptr : D.p.size ≤ F n L) (len : ℕ) :
    Estimate D s.mem len (warmFee c F len n L) :=
  cost_le (M := fun _ L => L) d.schedule input h.original.rows ptr (d.incoming h ok)
    (d.lengths L).1 (d.lengths L).2

/-- The only numerical caller hypothesis left is the binary width of the
incoming free pointer, indexed by the original rank and original CVP wire. -/
theorem warm (fit : Fits c ρ δ) (hf : HasRate F 0) (P : Program) :
    HasRate (warmFee c F P.length) (1 - gamma c) ∧
    HasRate (warmRoom c) (1 - gamma c) ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (S : Program) (U : Cost)
      (g : CVPBase.LLLState m n) (D : Data m n) (s : State),
      let L := (cvpBits B t).length
      LinearIndependent ℚ B.col → Regime.main c n = true →
      g ∈ (Greedy.law B (Driver.rounds n) S U).support → WarmInput g.basis t c S U D →
      Input D s.mem → D.p.size ≤ F n L → s.halted = false → At P s.pc (jointProgram s.pc) →
      Contract D P s (warmFee c F P.length n L) ∧
      ∀ a, D.next a ≤ D.p + warmRoom c n L := by
  refine ⟨warmFee_rate fit hf _,warmRoom_rate fit,?_⟩
  intro m n B t S U g D s L independent main hg d h ptr live place
  have orig := InputBounds.of_support independent t hg
  exact ⟨execute h live place (d.cost orig (Regime.runs_iff.mp main) h ptr _),
    d.allocation orig h.layout.pos⟩

end CVPRelease.JoinEnvelope
