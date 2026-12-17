import ExactCVP.ReleaseIncumbentExtract

/-! # A caller-independent payload bound and the placed logarithmic charge -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

open VerifyBlock (bitCount bitCount_eq)

/-- The maximum is used for the address width, including on zero-stride
inputs. It does not reserve or initialize any of the intervening memory. -/
def top (a b c d T X Y Z : ℕ) :=
  max (max (max a b) (max c (max d T))) (max (X+a*d) (max (Y+b*d) (Z+c*d)))

def window (a b c d T X Y Z w : ℕ) : Window :=
  ⟨258,top a b c d T X Y Z,2*w+3,by decide⟩

theorem layout (a b c d T w : ℕ) (high : High X Y Z) :
    Layout (window a b c d T X Y Z w) a b c d T X Y Z w := by
  have hd : d ≤ top a b c d T X Y Z := by unfold top; omega
  have bound : d.size ≤ addressBits (top a b c d T X Y Z) := Nat.size_le_size hd
  refine ⟨high,?_,?_,?_,?_,?_,?_,hd,?_,?_⟩
  all_goals first
    | simp only [window, Window.env, keyWidth, Nat.max_zero]; omega
    | unfold window top; dsimp only; omega

def addrWidth (a b c d T X Y Z pc : ℕ) :=
  bitCount a + bitCount b + bitCount c + bitCount d + bitCount T +
    bitCount X + bitCount Y + bitCount Z + bitCount pc + 8

def unitBound (A w : ℕ) := 1 + 3*A + Nat.pow (2*w + A + 6) 2

def budget (a b c d T X Y Z w pc : ℕ) : Adaptive.Charge :=
  ⟨14*d+45,unitBound (addrWidth a b c d T X Y Z pc) w * (14*d+45)⟩

theorem addrWidth_eq (a b c d T X Y Z pc : ℕ) :
    addrWidth a b c d T X Y Z pc =
      a.size + b.size + c.size + d.size + T.size + X.size + Y.size + Z.size + pc.size + 8 := by
  simp only [addrWidth, bitCount_eq]
  rfl

theorem max_size {x y n : ℕ} : (max x y).size ≤ n ↔ x.size ≤ n ∧ y.size ≤ n := by
  constructor
  · exact fun h => ⟨(Nat.size_le_size (le_max_left ..)).trans h,
      (Nat.size_le_size (le_max_right ..)).trans h⟩
  · rintro ⟨hx,hy⟩
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

theorem address_bound (a b c d T X Y Z pc : ℕ) :
    addressBits (max (top a b c d T X Y Z) (pc+75)) ≤ addrWidth a b c d T X Y Z pc := by
  have x := WalkFinish.sum_size X (a*d)
  have y := WalkFinish.sum_size Y (b*d)
  have z := WalkFinish.sum_size Z (c*d)
  have ax := WalkFinish.product_size a d
  have byy := WalkFinish.product_size b d
  have cz := WalkFinish.product_size c d
  have codeEnd : (pc+75).size ≤ max pc.size 7 + 1 := WalkFinish.sum_size pc 75
  change (max (top a b c d T X Y Z) (pc+75)).size ≤ _
  simp only [top, max_size, addrWidth_eq]
  omega

theorem price_le (a b c d T X Y Z w pc : ℕ) :
    let W := window a b c d T X Y Z w
    let A := addrWidth a b c d T X Y Z pc
    (W.env (pc+75)).width ≤ 2*w + A + 5 ∧ W.unit (pc+75) ≤ unitBound A w := by
  have bound := address_bound a b c d T X Y Z pc
  simp only [window, Window.env, Window.unit, price, unitBound]
  refine ⟨by omega,Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)⟩

theorem Return.move {len k : ℕ} {E : Finset ℕ} {cap : Adaptive.Charge}
    (ret : Return W L H s t len k E)
    (fuel : k ≤ cap.ticks) (cost : t.time ≤ s.time + cap.time) :
    Adaptive.Move H E cap s t ⟨k,t.time-s.time⟩ := by
  have member : t ∈ (run H k s).support := by rw [ret.span.run, PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H k s t member
  exact ⟨⟨ret.span.run,ret.live,(Nat.add_sub_of_le mono).symm,ret.writes⟩,
    fuel,Nat.sub_le_iff_le_add'.mpr cost⟩

/-- No well-formedness or initial space hypothesis is used. All charged
time is the difference of actual machine clocks. -/
theorem placed (ht : 0 < T) (high : High X Y Z) (fits : Fits J w)
    (h : Input J X Y Z g q o s.mem) (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let W := window a b c d T X Y Z w
    let k := ticks J ht g q o
    let E := footprint J ht g q o
    let A := addrWidth a b c d T X Y Z s.pc
    ∃ z, Return W (s.pc+75) H s z 75 k E ∧
      Adaptive.Move H E (budget a b c d T X Y Z w s.pc) s z ⟨k,z.time-s.time⟩ ∧
      PrefixIn text s.mem k E ∧ LinkedBounds.PrefixBounds H s k W.hi (2*w+A+5) ∧
      SameOutside E s.mem z.mem ∧
      Input J X Y Z g (Split.prefer J.cost q ((J.search ht).candidate g o)) o z.mem := by
  obtain ⟨z,ret,pre,fr,out,time⟩ := update_placed ht (layout _ _ _ _ _ _ high) fits h
    live here le_rfl
  obtain ⟨width,unit⟩ := price_le a b c d T X Y Z w s.pc
  exact ⟨z,ret,ret.move (ticks_le ..)
    (time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ unit) _)),pre,
    ret.span.prefix.mono le_rfl width,fr,out⟩

/-- The final tag test and optional zero writes need only the control cell
and the bit width of the absolute return address. -/
def finishWindow : Window := ⟨258,257,0,by decide⟩

def finishBudget (pc : ℕ) : Adaptive.Charge :=
  ⟨6,unitBound (bitCount pc+10) 0 * 6⟩

theorem finish_price (pc : ℕ) :
    finishWindow.unit (pc+6) * 6 ≤ (finishBudget pc).time := by
  have bound : addressBits (max 257 (pc+6)) ≤ pc.size + 10 := by
    change (max 257 (pc+6)).size ≤ _
    have hp : (pc+6).size ≤ max pc.size 3 + 1 := WalkFinish.sum_size pc 6
    rw [max_size]
    exact ⟨(show (257 : ℕ).size ≤ 9 by decide).trans (by omega), by omega⟩
  have eq : bitCount pc = pc.size := bitCount_eq pc
  simp only [finishBudget, eq, finishWindow, Window.unit, price, Window.env, unitBound]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _))

theorem finish_placed (old : Cached J q s.mem) (live : s.halted = false)
    (here : At H s.pc (extractCode s.pc)) :
    ∃ z, Return finishWindow (s.pc+6) H s z 6 (extractTicks q) extractWrites ∧
      Adaptive.Move H extractWrites (finishBudget s.pc) s z ⟨extractTicks q,z.time-s.time⟩ ∧
      PrefixIn extractText s.mem (extractTicks q) extractWrites ∧ Extracted J q z.mem := by
  obtain ⟨z,ret,pre,_,out,time⟩ := extract_placed (W := finishWindow) (by decide)
    old live here le_rfl
  have fuel : extractTicks q ≤ 6 := by cases q <;> simp [extractTicks]
  exact ⟨z,ret,ret.move fuel (time.trans (Nat.add_le_add_left (finish_price _) _)),pre,out⟩

#print axioms VerifyBlock.bitCount
#print axioms addrWidth
#print axioms unitBound
#print axioms window
#print axioms budget
#print axioms finishBudget
#print axioms address_bound
#print axioms price_le
#print axioms placed
#print axioms finish_placed

end CVPRelease.Incumbent
