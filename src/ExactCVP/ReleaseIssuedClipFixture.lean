import ExactCVP.ReleaseIssuedClipAsk

/-! # Relocated signed rectangular fixture with arbitrary stale low memory -/

namespace CVPRelease.IssuedClip.Boundary

open LinftySVP.Algorithm (Memory State Program init run execute)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open QueryRAM.Boundary (left right answer signed_values fixture)
open Decode.Boundary (guest writer_trial Resident)
open CVPRelease.Flow (Exit)
open Simulation (Mark)
open Spec (Coeff svpBits)

def call : NetTape.Call 3 2 := ⟨answer,right,-2⟩
def basis := QueryRAM.rational left 6

def host (ws : List ℤ) : Program :=
  [.halt,.halt,.halt] ++ program 3 (guest ws) ++ [.randBit 18,.halt]

noncomputable def bank (old : ℕ → ℤ) : Memory :=
  Finsupp.onFinset (Finset.range 287) (fun i => if i < 287 then old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)

noncomputable def initial (old : ℕ → ℤ) (u : ℕ) : State :=
  let a := (((bank old).update 222 (-2)).update 226 264).update 240 3
  let b := ((a.update 241 258).update 242 282).update 243 6
  let c := (b.update 244 (u : ℤ)).update 245 285
  { init ((fixture c).update 204 287) with pc := 3, time := 43 }

theorem layout : Layout 258 264 268 287 282 285 3 2 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,
      apart_disjoint (.inl (by decide)),apart_disjoint (.inl le_rfl)⟩,
    by decide,by decide,by decide,by decide,le_rfl,
    apart_disjoint (.inl (by decide)),apart_disjoint (.inl (by decide)),
    apart_disjoint (.inl (by decide)),apart_disjoint (.inl (by decide)),
    apart_disjoint (.inl le_rfl),apart_disjoint (.inl (by decide)),apart_disjoint (.inl le_rfl)⟩

theorem entry (old : ℕ → ℤ) (u : ℕ) :
    Issued.Entry 258 264 268 287 6 (-2) left right (initial old u).mem ∧
    Reserved 3 258 282 u 285 6 (initial old u).mem ∧
    (initial old u).mem 246 = old 246 ∧ (initial old u).mem 255 = old 255 ∧
    (initial old u).mem 282 = old 282 ∧ (initial old u).mem 285 = old 285 := by
  unfold initial
  dsimp only
  refine ⟨⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals try
    intro i j
    fin_cases i <;> fin_cases j
  all_goals first
    | (intro i hi
       change (fixture _).update 204 287 i = 0
       unfold fixture
       dsimp only
       repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
       simp [bank,Nat.not_lt.mpr hi])
    | simp [init,FasterSVP.RAM.init,fixture,Finsupp.update_apply,bank,left,right]

variable {old : ℕ → ℤ} {ws : List ℤ} {u : ℕ} {v : Exit (Coeff 2)} {y : Exit Mark}

structure Case (old : ℕ → ℤ) (u : ℕ) (ws : List ℤ) (y : Exit Mark) (v : Exit (Coeff 2)) : Prop where
  coupled : ∃ T μ ν, Run (host ws) (guest ws) (initial old u) 258 264 268 287 282 285 u 6
    left basis call T μ ν ∧ y ∈ μ.support ∧ v ∈ ν.support
  visit : Visit (host ws) 258 264 287 282 285 u 6 left basis call y v
  words : Resident 0 ws y.value.guest.mem
  path : v.state ∈ (run (host ws) v.ticks (initial old u)).support
  live : v.state.halted = false
  next : (host ws)[v.state.pc]? = some (.randBit 18)
  bank : v.state.mem 246 = old 246 ∧ v.state.mem 255 = old 255
  clean : Guest.Clean (Issued.frontier 287 (length call)) v.state.mem
  kept : Edge.TableAt v.state.mem 258 left ∧ Edge.TableAt v.state.mem 264 right
  result : Edge.RowAt v.state.mem 285 v.value
  zeros : Edge.RowAt v.state.mem 282 (0 : Fin 3 → ℤ)

theorem execute_case (old : ℕ → ℤ) (u : ℕ) (ws : List ℤ) :
    ∃ y v, Case old u ws y v := by
  obtain ⟨T,trial,res⟩ := writer_trial (svpBits call.query) ws
  obtain ⟨input,reserve,first,last,_,_⟩ := entry old u
  have site : At (host ws) (initial old u).pc (program (initial old u).pc (guest ws)) :=
    embedded [.halt,.halt,.halt] (guest ws) [.randBit 18,.halt]
  have pos : (0 : ℤ) < 6 := by decide
  have fit : 2 ≤ length call := le_trans (by decide) Issued.Boundary.long
  obtain ⟨μ,ν,h⟩ := total (c := call) layout reserve input pos (QueryRAM.rational_rep left pos)
    signed_values.symm (by decide) fit rfl le_rfl site trial.1
  obtain ⟨y,hy⟩ := μ.support_nonempty
  obtain ⟨v,hv,visit⟩ := h.continues hy
  have mem : Simulation.result y ∈ (execute (guest ws) (svpBits call.query) (T+1)).support := by
    rw [← h.issued.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  obtain ⟨_,reach,pc,live,_,_,_,out,_⟩ := h.exit hv
  refine ⟨y,v,⟨T,μ,ν,h,hy,hv⟩,visit,res _ mem,reach,live,?_,
    ⟨(out.caller 246 (by decide) (by decide)).trans first,
      (out.caller 255 (by decide) (by decide)).trans last⟩,out.clean,
    ⟨out.finished.matrix,out.change⟩,(h.result hv).2.2.2,out.finished.init.target⟩
  let head : Program := [.halt,.halt,.halt] ++ program 3 (guest ws)
  have eq : v.state.pc = head.length := by
    rw [pc,show head.length = 3 + (program 3 (guest ws)).length from List.length_append]
    rfl
  change (head ++ [.randBit 18,.halt])[v.state.pc]? = _
  rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

end CVPRelease.IssuedClip.Boundary
