import ExactCVP.ReleaseOrderPair

/-! # The second orientation uses a fresh tape and the actual first frontier -/
namespace CVPRelease.OrderPair
open LinftySVP.Algorithm (Program State Memory addressBits)
open Spec (Coeff)
open DenseFeed (Side Source Input)
open OrderFrame (free Ready Completed Published Execution Separate Compatible Journey)
open OrderSide (SignedData)
open FlagImage (Stage)
open CVP.Parameters (Fits)

variable {m n : ℕ}

noncomputable def law (d : Source m n) (Z : Program) (T : ℕ → ℕ) :=
  (OrderSide.law d .forward Z T).bind fun x => (OrderSide.law d .reverse Z T).map (Prod.mk x)

noncomputable def saveFee (d : Source m n) (u : Memory) :=
  OrderFrame.fee 44 (OrderFrame.savedBits u) (addressBits (free d.F))
noncomputable def returnFee (d : Source m n) (u : Memory) (w : ℕ) :=
  OrderFrame.fee 49 (OrderFrame.savedBits u) (addressBits (cap d w))

def firstFee (d : Source m n) (P Z : Program) (K w pc : ℕ) :=
  OrderSide.price (atFree d (free d.F)) .forward Z P.length K w (left pc)
def secondFee (d : Source m n) (P Z : Program) (K w pc : ℕ) :=
  upper d .reverse Z P.length K w (right pc Z) (cut d w)

noncomputable def price (d : Source m n) (P Z : Program) (K w : ℕ) (s : State) :=
  let fee := returnFee d s.mem w
  saveFee d s.mem + (firstFee d P Z K w s.pc + (fee + (secondFee d P Z K w s.pc + fee)))

def Output (d : Source m n) (P Z : Program) (w : ℕ) (s : State)
    (xy : Option (Coeff n) × Option (Coeff n)) (v : State) :=
  v.pc = finish s.pc Z ∧ v.halted = false ∧
    OrderFrame.Result P d.F (cap d w) (w+2) (w+2) s xy v

variable {d : Source m n} {P Z : Program} {s a b c : State} {T : ℕ → ℕ}
    {f k w K : ℕ} {x : Option (Coeff n)} {ρ δ : ℝ}

theorem second (fit : Fits d.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (input : Input d s.mem) (data : SignedData d w) (p : Sites P Z s.pc)
    (leg : OrderFrame.FirstLeg P d.F f (w+2) k s a b c x)
    (small : f ≤ cut d w) (old : Separate d.F b.mem x)
    (pc : c.pc = right s.pc Z) :
    ∃ ν, Stage P c (secondFee d P Z K w s.pc + returnFee d s.mem w)
      ((OrderSide.law d .reverse Z T).map (Prod.mk x)) (Output d P Z w s) ν := by
  have setup := leg.post.ready
  have h := input_at input setup
  obtain ⟨ν,body⟩ := OrderSide.execute (o:=.reverse) (d:=atFree d f)
    fit calls rate h (bounds data f) leg.between.path.live (by rw [pc];exact p.second)
  have returned (z) (hz : z ∈ ν.support) := (body.post z hz).1
  rw [pc] at body
  have widen := SearchFork.weaken body (upper_bound d .reverse Z P.length K w (right s.pc Z) small)
  refine widen.next (Prod.mk x) ?_
  intro y hy _
  have ans := returned y hy
  have loc : y.state.pc = last s.pc Z := by rw [ans.pc,pc,last]
  obtain ⟨g,hg,done⟩ := ans.done
  rw [endAt_eq] at hg
  have within : g ≤ cap d w := hg.trans (Nat.add_le_add_right small _)
  have ok := Compatible.of_separate old (separate ans setup.room)
  obtain ⟨z,store,published,_⟩ := OrderFrame.finish_placed setup done ans.live
    (by rw [loc];exact p.close)
  have path : Journey P d.F f g (w+2) (w+2) k y.ticks s a b c y.state z x y.value :=
    ⟨leg.start,leg.first,leg.between,body.segment.physical _ hy,store,
      leg.ready,leg.done,leg.post,done,published⟩
  exact ⟨z,store.budget within,by rw [store.next,loc];rfl,store.path.live,
    a,b,c,y.state,f,g,k,y.ticks,path,within,path.deliver ok⟩

theorem execute (fit : Fits d.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (input : Input d s.mem) (data : SignedData d w) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program s.pc Z)) :
    ∃ μ, Stage P s (price d P Z K w s) (law d Z T) (Output d P Z w s) μ ∧
      μ.map (fun z => OrderFrame.readPair n z.state.mem) = law d Z T := by
  have p := sites site
  have entry : OrderFrame.Entry d.F s.mem := ⟨input.layout.high,input.words.frontier,input.clean⟩
  obtain ⟨a,start,ready,_⟩ := OrderFrame.start_placed entry live p.save
  have loc : a.pc = left s.pc := start.next
  obtain ⟨ν,body⟩ := OrderSide.execute (o:=.forward) (d:=atFree d (free d.F))
    fit calls rate (input_at input ready) (bounds data _) start.path.live (by rw [loc];exact p.first)
  rw [loc] at body
  let fee := returnFee d s.mem w
  have rest : ∃ μ, Stage P a
      (firstFee d P Z K w s.pc + (fee + (secondFee d P Z K w s.pc + fee)))
      (law d Z T) (Output d P Z w s) μ := by
    refine body.follow (fun x => (OrderSide.law d .reverse Z T).map (Prod.mk x)) ?_
    intro z hz out
    obtain ⟨f,hf,one⟩ := out.done
    rw [endAt_eq] at hf
    have pc : z.state.pc = middle s.pc Z := by rw [out.pc,loc,middle]
    obtain ⟨c,save,pub,_⟩ := OrderFrame.between_placed ready one out.live (by rw [pc];exact p.store)
    have leg : OrderFrame.FirstLeg P d.F f (w+2) z.ticks s a z.state c z.value :=
      ⟨start,ready,body.segment.physical _ hz,one,save,pub⟩
    have next : c.pc = right s.pc Z := by rw [save.next,pc];rfl
    obtain ⟨_,other⟩ := second fit calls rate input data p leg hf (separate out le_rfl) next
    exact other.before (save.budget (hf.trans (Nat.le_add_right ..)))
  obtain ⟨_,following⟩ := rest
  obtain ⟨μ,run⟩ := following.before start.physical
  refine ⟨μ,run,?_⟩
  rw [← run.law,PMF.map,PMF.map]
  refine CVPRelease.Flow.bind_on fun z hz => ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,delivered⟩ := (run.post z hz).1.2.2
  exact congrArg PMF.pure delivered.read

#print axioms second
#print axioms execute
end CVPRelease.OrderPair
