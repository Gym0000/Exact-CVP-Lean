import ExactCVP.ReleaseSearchJoin

/-!
# Feeding the reduced-coordinate answer of either arm to one physical exit

The output width is obtained from the unconditional support, including
bad preliminary calls. The local transport proof only has to act on a
row and a change of basis with those widths.
-/
namespace CVPRelease.SearchFork
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis Coeff cvpBits)
open FlagImage (Local Stage Budget)
open Greedy (Tapes replay)
open CVPRelease.Flow (Exit)
open ResultBits (digits)

structure Pieces where
  project : ℕ → Program
  update : ℕ → Program
  arms : Arms
  push : ℕ → Program

def route (r : Arms) (write : ℕ → Program) (c : Schedule) (S Z : Program) (pc : ℕ) :=
  code r c S Z pc ++ write (finish r c S Z pc)

def Pieces.toGate (g : Pieces) : FlagGate.Pieces :=
  ⟨g.project,g.update,route g.arms g.push⟩

def link (g : Pieces) := FlagGate.link g.toGate
def atFork (g : Pieces) (S : Program) := FlagImage.tailPC (FlagGate.parts g.toGate) S
def atPush (g : Pieces) (c : Schedule) (S Z : Program) :=
  finish g.arms c S Z (atFork g S)

variable {g : Pieces} {H S Z : Program} {U : Cost} {T : ℕ → ℕ} {c : Schedule}
    {m n : ℕ} {b : Budget} {F lo hi fee fields : Cost} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {s : State}

theorem endPC (g : Pieces) (c : Schedule) (S Z : Program) :
    192+(ColumnGate.prepend (FlagImage.body (FlagGate.parts g.toGate)) c S Z).length =
      atPush g c S Z + (g.push (atPush g c S Z)).length := by
  let p := FlagGate.parts g.toGate
  have e : atFork g S = 261 + (FlagImage.outer p S).length := FlagImage.tail_eq p S
  have a := code_end g.arms c S Z (atFork g S)
  change 192+(ColumnRAM.code 192 ++ (FlagImage.outer p S ++
    route g.arms g.push c S Z (atFork g S))).length = _
  simp only [route,List.length_append,ColumnRAM.code_length,atPush]
  omega

def Return (write : ℕ → Program) (H : Program) (pc : ℕ) (F fee fields : Cost) : Prop :=
  ∀ {n L : ℕ} (C : Tiny.Change n) (v : Coeff n) (z : State), n ≤ L →
    Output L (F n L) C v z → z.pc = pc → Guest.Placed H pc (write pc) →
    Edge.FitsTable (digits L) C → Edge.Fits (digits L) v →
    ∃ u, Local H z u (fee n L) ∧ u.pc = pc+(write pc).length ∧
      ExitFields.Row L (fields n L) ⟨Tiny.push C v,u,0⟩

def Build (g : Pieces) (c : Schedule) (S Z : Program) (U : Cost) (T : ℕ → ℕ)
    (b : Budget) (lo hi F : Cost) : Prop :=
  ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
  ∀ x ∈ (Greedy.history A (Driver.rounds n) S U n).support,
    let L := (cvpBits A t).length
    Tasks g.arms (link g c S Z) S Z U T c b (atFork g S) A t x (lo n L) (hi n L) (F n L)

def bound (g : Pieces) (c : Schedule) (S Z : Program) (lo hi F fee : Cost) : Cost :=
  fun n L => cost g.arms c S Z (atFork g S) (lo n L) (hi n L) (F n L) + fee n L

theorem assemble (arms : Build g c S Z U T b lo hi F)
    (write : Return g.push (link g c S Z) (atPush g c S Z) F fee fields) :
    FlagImage.Search (FlagGate.parts g.toGate) c S Z U T b (bound g c S Z lo hi F fee) fields := by
  intro m n A t full x hx state ready start installed L
  let J := (replay A x n).change
  let ends (v : Coeff n) (u : State) :=
    u.pc = atPush g c S Z + (g.push (atPush g c S Z)).length ∧
      ExitFields.Row L (fields n L) ⟨v,u,0⟩
  have pl : Guest.Placed (link g c S Z) (atFork g S)
      (code g.arms c S Z (atFork g S) ++ g.push (atPush g c S Z)) := by
    rw [start] at installed
    exact installed
  have right := Compile.placed_right pl
  rw [code_end] at right
  obtain ⟨μ,step⟩ := join (arms m n A t full x hx) (sites (Compile.placed_left pl))
    ⟨ready.live,ready.well,ready.stored⟩ start
  have act (z) (hz : z ∈ μ.support)
      (post : reached (atPush g c S Z) L (F n L) J z.value z.state) :
      ∃ u, Local (link g c S Z) z.state u (fee n L) ∧ ends (Tiny.push J z.value) u := by
    have mem : z.value ∈ (Reduced.law (replay A x n).basis t c S Z U T).support := by
      rw [← step.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    have widths := Reduced.all full hx mem
    exact write J z.value z.state (InputBounds.input full t).cols post.2 post.1 right
      widths.1 widths.2
  obtain ⟨ν,done⟩ := step.next (Tiny.push J) act
  refine ⟨ν,done.segment,done.law.trans (Reduced.transport _ _).symm,?_⟩
  intro y hy
  obtain ⟨⟨pc,row⟩,time⟩ := done.post y hy
  exact ⟨⟨row.live,row.buffer⟩,pc.trans (endPC g c S Z).symm,time⟩

/-- The remaining obligations are explicit and separated by their live PCs. -/
def Pending (g : Pieces) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ reserve pre post : Cost, HasRate reserve 0 ∧ HasRate pre 0 ∧ HasRate post 0 ∧
      (∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
        FlagImage.Kernel (FlagGate.parts g.toGate) (link g c S Z) S c
          (FlagGate.budget c reserve pre post) A t) ∧
      ∃ lo hi F fee fields, HasRate lo 0 ∧ HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
        HasRate fee 0 ∧ HasRate fields 0 ∧
        Build g c S Z (Rect.cost hs) T (FlagGate.budget c reserve pre post) lo hi F ∧
        Return g.push (link g c S Z) (atPush g c S Z) F fee fields

theorem quantitative (h : Pending g) : Public.QuantitativeReduction (link g) := by
  apply FlagGate.quantitative
  intro c S Z ρ δ fit hs hz T K positive rateZ calls
  obtain ⟨reserve,pre,post,hr,hp,hq,kernel,lo,hi,F,fee,fields,hl,hh,hF,hfee,hfields,arms,write⟩ :=
    h fit hs hz T K positive rateZ calls
  have hrank := sub_nonneg.mpr fit.alpha_lt_one.le
  exact ⟨reserve,pre,post,hr,hp,hq,kernel,bound g c S Z lo hi F fee,fields,
    (rate hrank (hl.raise hrank) hh hF).add (hfee.raise hrank),hfields,assemble arms write⟩

theorem reduction (h : Pending g) : Spec.Reduction (link g) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms route
#print axioms link
#print axioms endPC
#print axioms assemble
#print axioms quantitative
#print axioms reduction
end CVPRelease.SearchFork
