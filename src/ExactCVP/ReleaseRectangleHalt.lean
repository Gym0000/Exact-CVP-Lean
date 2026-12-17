import ExactCVP.ReleaseRectangle

/-!
# Independent observation by actually halting after the rectangular search

The end-to-end claim here concerns the native run distribution. It only
inspects the three returned index words, never the proof labels.
-/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State run run_add run_one step_halt run_halted
  peak_le_initial_plus_twice_elapsed)
open CVP.Parameters
open CVP.Checks.AVW.Vectors (TripleIndex)
open FullTile (Locations)
open CVPRelease.Flow
open scoped ENNReal

variable {a b c d n w K B F : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {H Z : Program} {T : ℕ → ℕ} {ρ δ : ℝ} {plan : Schedule} {s : State}
    {μ : PMF (Exit (TripleIndex a b c))}

def testProgram (Z : Program) : Program := program 0 Z ++ [.halt]

def halted {α : Type} (x : Exit α) := x.state.advance 1 x.state.pc x.state.mem true

theorem Complete.later (h : Complete H Z T plan K n w B l J s μ)
    (stopper : H[s.pc+(program s.pc Z).length]? = some .halt)
    (enough : ticks plan K w n d B s.pc Z.length a b c + 1 ≤ F) :
    run H F s = μ.map halted := by
  rw [h.physical.resume F (by omega), PMF.map]
  apply Flow.bind_on
  intro x hx
  have ret := (h.valid x hx).1
  have fetch : H[x.state.pc]? = some .halt := by rw [ret.pc]; exact stopper
  have bounded := h.physical.bounded x hx
  rw [show F-x.ticks = 1+(F-x.ticks-1) by omega,run_add,run_one,
    step_halt _ _ ret.live fetch,PMF.pure_bind]
  exact run_halted _ _ _ rfl

def Good (J : Split.IntInput a b c d) (u : State) : Prop :=
  ∃ p, read u.mem = indices p ∧ J.Optimal p

structure Closed (J : Split.IntInput a b c d) (l : Locations) (s : State)
    (fee : ℕ) (ν : PMF State) : Prop where
  all : ∀ u ∈ ν.support, u.halted = true ∧ u.time ≤ s.time + fee ∧
    u.peak ≤ s.peak + 2*fee ∧ (∃ p : TripleIndex a b c, read u.mem = indices p) ∧
    (∀ j, 257 ≤ j → j < l.pad → u.mem j = s.mem j)
  success : (2:ℝ≥0∞)/3 ≤ ν.toOuterMeasure {u | Good J u}

theorem Complete.closed (h : Complete H Z T plan K n w B l J s μ)
    (wf : LinftySVP.Algorithm.WellFormed s) (calls : Signed.Calls Z T)
    (stopper : H[s.pc+(program s.pc Z).length]? = some .halt)
    (enough : ticks plan K w n d B s.pc Z.length a b c + 1 ≤ F) :
    Closed J l s (price plan K w n d B s.pc Z a b c l + 1) (run H F s) := by
  have full := h.later stopper enough
  have same (y) (hy : y ∈ μ.support) : read (halted y).mem = indices y.value := by
    have sel := (h.valid y hy).1.selected
    change read y.state.mem = _
    simp only [read,sel.x,sel.y,sel.z,Int.toNat_natCast,indices]
  constructor
  · intro u hu
    have peak := peak_le_initial_plus_twice_elapsed H _ s u wf hu
    rw [full] at hu
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨ret,time,_⟩ := h.valid y hy
    have fee : (halted y).time ≤ s.time + (price plan K w n d B s.pc Z a b c l + 1) :=
      (Nat.add_le_add_right time 1).trans_eq (Nat.add_assoc ..)
    exact ⟨rfl,fee,by omega,⟨y.value,same _ hy⟩,ret.prior⟩
  · obtain ⟨I,fit,search,_,best⟩ := J.rational_model (Nat.two_pow_pos (block n))
    have success := I.success fit (Nat.two_pow_pos (block n)) calls
    rw [search,best,← h.law,PMF.toOuterMeasure_map_apply] at success
    rw [full,PMF.toOuterMeasure_map_apply]
    apply success.trans
    apply μ.toOuterMeasure_mono
    rintro y ⟨opt,hy⟩
    exact ⟨y.value,same _ hy,opt⟩

theorem closed (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (h : Start l J (2^block n) w B s) (base : s.pc = 0)
    (enough : ticks plan K w n d B 0 Z.length a b c + 1 ≤ F) :
    Closed J l s (price plan K w n d B 0 Z a b c l + 1) (run (testProgram Z) F s) := by
  have here : Guest.Placed (testProgram Z) s.pc (program s.pc Z) := by
    rw [base]
    intro j hj
    rw [Nat.zero_add,testProgram,List.getElem?_append_left hj]
  have stop : (testProgram Z)[s.pc+(program s.pc Z).length]? = some .halt := by
    rw [base,Nat.zero_add,testProgram,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  obtain ⟨μ,e⟩ := execute fit calls rate h here
  have good := e.closed (F := F) h.well calls stop (by rw [base]; exact enough)
  rw [base] at good
  exact good

#print axioms testProgram
#print axioms closed
end CVPRelease.Rectangle
