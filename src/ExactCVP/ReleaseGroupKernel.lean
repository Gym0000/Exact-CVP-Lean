import ExactCVP.ReleaseGroupPass

/-!
# A complete single orientation on the charged machine

There is one position for the linked ZWT call and one backward edge,
independently of the count and every random draw. The quota is computed by
the outer orientation test. Here it is a resident word, checked as part
of GroupGate.Input. No group size, balance or answer is an input.
-/
namespace CVPRelease.GroupKernel
open LinftySVP.Algorithm (Program State WellFormed)
open GroupGate (Data)
open GroupEngine (Budget)
open GroupState (Room Result)
open GroupVisit (Source increment tileRate work body)
open GroupCycle (first last Enough One)
open FlagImage (Stage)
open Spec (Basis Coeff)
open CVP.Parameters (Fits)

variable {m n : ℕ}

def finish (pc : ℕ) (Z : Program) := pc + (3235 + 16*Z.length)

def program (pc : ℕ) (Z : Program) :=
  GroupCycle.program (body Z) (finish pc Z) pc

theorem length (pc : ℕ) (Z : Program) : (program pc Z).length = 3235+16*Z.length := by
  rw [program,GroupCycle.program,List.length_append,GroupEntry.length,
    GroupCycle.length,GroupVisit.body_length];omega

/-- This allocation is additive in the initial address. No numerical
old pointer or previous capacity appears in the increment. -/
def growth (D : Data m n) (w : ℕ) :=
  BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q +
    GroupBuild.space D.Q D.v m n + D.Q*increment D w

def basics (D : Data m n) (w : ℕ) : Budget := ⟨0,0,0,w+2,growth D w⟩

def funds (D : Data m n) (Z : Program) (K w pc : ℕ) : Budget :=
  let b := basics D w
  let firstPC := pc+806
  let p := firstPC+2
  let u := work D Z K w p (finish pc Z) b
  ⟨first D firstPC + u + last D b firstPC,tileRate D Z K w (p+884) b,
    first D firstPC + last D b (finish pc Z),b.width,b.growth⟩

def price (D : Data m n) (P Z : Program) (s : State) (K w : ℕ) :=
  GroupEngine.price D P s (finish s.pc Z) (funds D Z K w s.pc)

theorem reprice (D : Data m n) (Z : Program) (K w pc endPC : ℕ) (b : Budget)
    (group tile finish : ℕ) :
    work D Z K w pc endPC {b with group, tile, finish} = work D Z K w pc endPC b := by
  simp only [work,GroupVisit.allowance,GroupVisit.unit,GroupVisit.inspectPrice,GroupVisit.loader,
    GroupClear.limit,tileRate,GroupVisit.overhead,GroupVisit.saveWidth,GroupVisit.scoreCost]

theorem enough (D : Data m n) (Z : Program) (K w pc : ℕ) :
    let b := funds D Z K w pc
    Enough D (pc+806) (finish pc Z) (work D Z K w (pc+806+2) (finish pc Z) b) b := by
  intro b
  constructor
  · unfold b funds
    rw [reprice D Z K w (pc+806+2) (finish pc Z) (basics D w)];exact le_rfl
  · exact le_rfl

theorem room (D : Data m n) (Z : Program) (K w pc : ℕ) (pos : 0 < D.u) (hi : 265 ≤ D.p) :
    Room D (funds D Z K w pc) (increment D w) := by
  refine ⟨hi,?_,?_⟩
  · have front : D.base+2*D.Q ≤
        D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q :=
      BucketJoint.frontier_bound pos le_rfl
    change GroupAbort.stop D ≤ D.p + growth D w
    unfold GroupAbort.stop growth;omega
  · intro a ok
    have size := (D.size a ok).le.trans (D.fits a ok)
    have front : (D.src a).d ≤ D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q :=
      BucketJoint.frontier_bound pos size
    have space : GroupBuild.space (D.e a) D.v m n ≤ GroupBuild.space D.Q D.v m n := by
      unfold GroupBuild.space;gcongr
    change (D.plan a).next + D.Q*increment D w ≤ D.p + growth D w
    rw [Data.plan,GroupBuild.plan_end]
    unfold growth;omega

variable {D : Data m n} {a : D.Draw} {P Z : Program} {s : State} {A : Basis m n}
    {t t₁ t₂ : Fin m → ℚ} {K w target : ℕ} {T : ℕ → ℕ} {ρ δ : ℝ}

theorem one (fit : Fits D.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (src : Source D A t t₁ t₂ s (funds D Z K w s.pc) target w)
    (site : Guest.Placed P (s.pc+806+2) (body Z (finish s.pc Z) (s.pc+806+2))) :
    let b := funds D Z K w s.pc
    One D a P Z T s A t t₁ t₂ (body Z) (s.pc+806) (finish s.pc Z)
      (work D Z K w (s.pc+806+2) (finish s.pc Z) b) (increment D w) b := by
  intro b
  have high := src.high.1.trans (Nat.le_of_add_right_le src.input.layout.rows.bound)
  have r := room D Z K w s.pc src.input.layout.pos high
  constructor
  · intro d ds c x z start bad
    have inside := site
    unfold body GroupVisit.admit at inside
    obtain ⟨y,run,out⟩ := GroupVisit.halt r (Nat.le_add_right ..) src.input.layout src.scale
      src.fit.toBounds start bad (Compile.placed_left (Compile.placed_left inside))
    have le : OnlineLimit.preparation (GroupVisit.raw D a)
        (GroupVisit.unit D b (s.pc+806+2) (finish s.pc Z) w) d ≤
        OnlineLimit.preparation (GroupVisit.raw D a)
          (work D Z K w (s.pc+806+2) (finish s.pc Z) b) d :=
      Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    obtain ⟨k,bound,path⟩ := run.run
    exact ⟨y,⟨⟨k,bound.trans le,path⟩,run.time.trans (Nat.add_le_add_left le _),run.live⟩,out⟩
  · intro d ds c x z start raw bill ok
    rw [GroupVisit.back_eq]
    exact GroupVisit.pass fit calls rate src r le_rfl start ok site

theorem execute (fit : Fits D.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (src : Source D A t t₁ t₂ s (funds D Z K w s.pc) target w)
    (live : s.halted = false) (wf : WellFormed s)
    (site : Guest.Placed P s.pc (program s.pc Z)) :
    ∃ μ, Stage P s (price D P Z s K w)
      (DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T)
      (Result D s (finish s.pc Z) (funds D Z K w s.pc)) μ ∧
      μ.map (fun y => GroupEngine.read n y.state.mem) =
        DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T := by
  have high := src.high.1.trans (Nat.le_of_add_right_le src.input.layout.rows.bound)
  exact GroupCycle.execute src.input src.clean live wf site
    (room D Z K w s.pc src.input.layout.pos high) (enough D Z K w s.pc)
    (fun here _ _ => one fit calls rate src here)

#print axioms program
#print axioms length
#print axioms enough
#print axioms room
#print axioms one
#print axioms execute
end CVPRelease.GroupKernel
