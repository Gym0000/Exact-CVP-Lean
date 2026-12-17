import ExactCVP.ReleaseListBack

/-! # Conditional machine implementations of both list operations

The numerical budgets are universal over supported children and raw
lists. No builder, sample source, clean-up routine or extra randomness
is passed as an algorithmic hypothesis.
-/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data)
open SpineLaw (Rows)
open Spec (Coeff)
open CVPRelease.Flow (Exit)

def hot (pc : ℕ) := roots pc ++ RootReturn.hot (pc+9537)
def cold (pc : ℕ) := roots pc ++ RootReturn.cold (pc+9537)

theorem hot_length (pc : ℕ) : (hot pc).length = 10373 := by
  rw [hot,List.length_append,roots_length,RootReturn.hot_length]

theorem cold_length (pc : ℕ) : (cold pc).length = 10523 := by
  rw [cold,List.length_append,roots_length,RootReturn.cold_length]

variable {m n H g a extra limit work w unit grow tail : ℕ}
    {D : Data m n} {s : State} {P : Program}

theorem hot_call (move : AuxRequest.Positioned) (h : Entry D H g a s)
    (cost : Budget D H g a unit grow P s) (rc : RootBudget h P grow work extra)
    (fee : HotFee D H extra limit tail s.pc) (site : Guest.Placed P s.pc (hot s.pc)) :
    ∃ μ, Stage P s (price D H g a unit grow s.pc + work + tail) (issued D)
      (Table H limit s) μ ∧
      μ.map (fun e => TrimRAM.readRows n e.state.mem) = issued D := by
  unfold hot at site
  obtain ⟨ν,run,_⟩ := generate move h cost rc (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [roots_length] at rest
  obtain ⟨μ,finished⟩ := run.next (c:=tail) (after:=Table H limit s) D.out (by
    intro e he res
    have mem : e.value ∈ (rawLaw D).support := by
      rw [← run.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩
    exact table res mem fee (by rw [res.pc];exact rest))
  rw [issued_eq] at finished
  exact ⟨μ,finished,Eq.trans (CVPRelease.Repeat.map_on fun e he =>
    (finished.post e he).1.read) finished.law⟩

theorem cold_call (move : AuxRequest.Positioned) (h : Entry D H g a s)
    (cost : Budget D H g a unit grow P s) (rc : RootBudget h P grow work extra)
    (fee : ColdFee D H extra limit tail w s.pc) (site : Guest.Placed P s.pc (cold s.pc)) :
    let ans := (issued D).map (CleanList.choose D.A D.t)
    ∃ μ, Stage P s (price D H g a unit grow s.pc + work + tail) ans
        (Winner H limit w s) μ ∧
      μ.map (fun e => Edge.rowView e.state.mem (e.state.mem 217).toNat n) = ans := by
  intro ans
  unfold cold at site
  obtain ⟨ν,run,_⟩ := generate move h cost rc (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [roots_length] at rest
  obtain ⟨μ,finished⟩ := run.next (c:=tail) (after:=Winner H limit w s) D.answer (by
    intro e he res
    have mem : e.value ∈ (rawLaw D).support := by
      rw [← run.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩
    exact winner res mem fee (by rw [res.pc];exact rest))
  rw [solved_eq] at finished
  refine ⟨μ,finished,Eq.trans ?_ finished.law⟩
  apply CVPRelease.Repeat.map_on
  intro e he
  obtain ⟨r,_,ptr,_,_,_,_,_,row,_⟩ := (finished.post e he).1.data
  rw [ptr,Int.toNat_natCast]
  exact funext row

#print axioms hot
#print axioms cold
#print axioms hot_length
#print axioms cold_length
#print axioms hot_call
#print axioms cold_call
end CVPRelease.ListSpine
