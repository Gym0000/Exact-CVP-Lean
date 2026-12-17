import ExactCVP.ReleaseCachePriceController

/-! # One physical setup, two selector arrays and three callable instances -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Cost HasRate Schedule Fits cold)
open Spec (Basis Coeff cvpBits)
open SpineBudget (basis)
open Greedy (Tapes)
open InputBounds (W)
open GridSwitch (listAt)
open HotSetup (finish)
open WarmClear (readX readV scaleAt)
open TapeRAM (Tape)
open GridSolve (decode)

variable {m n L b i j F h : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {us : List (Coeff n)} {c : Schedule} {s z : State}
    {P : Program} {w : Tape n}

/-- The direct cache pointer is remembered from the pre-draw state.
Register 210 is scratch during setup. The two new pairs of pointers
are read at the post-draw state. -/
structure Trial (c : Schedule) (h j F : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (us : List (Coeff n)) (w : Tape n) (s z : State) : Prop where
  returned : HotSetup.ControllerExit c s j F B t x us w z
  tables : Banks (cvpBits B t).length (finish F m n) c (basis B x) z.mem
  direct : Resident (gateSize c h n (cvpBits B t).length) (finish F m n)
    (s.mem 244).toNat (s.mem 210).toNat (GramRebase.current B t x n)
    (GramScale.rhs B t) (Twice.inputDen B t) (basis B x) t z.mem
  shifted : Shifted (gateSize c h n (cvpBits B t).length) (finish F m n)
    (basis B x) t w z.mem
  movements : GridArgs.hotRows n z.mem = us
  old : ∀ i, 257 ≤ i → i < F → z.mem i = s.mem i

/-- The selector and movement banks, original cache and both shifted
caches survive together on every branch of the exact fair stage. -/
theorem positions (full : LinearIndependent ℚ B.col) (ready : Positions.Ready c B t x us s)
    (site : Guest.Placed P s.pc (HotSetup.code s.pc)) (h : ℕ) :
    let L := (cvpBits B t).length
    ∃ j F μ, F = (s.mem 212).toNat ∧
      HotSetup.Entry j F (basis B x) t s.mem ∧ HotSetup.Rows j F m us s.mem ∧
      HotSetup.Execution true P s j F (GramRebase.stageWidth L) (basis B x) t μ ∧
      FlagImage.Stage P s (HotSetup.budget c s.pc n L) (Draw.fairBits n)
        (fun w z => Trial c h j F B t x us w s z) μ := by
  intro L
  obtain ⟨j,F,μ,entry,rows,exec,stage,_⟩ := HotSetup.positions full ready site
  have eq : (s.mem 212).toNat = F := by rw [entry.free,Int.toNat_natCast]
  have cap := ready.bound
  rw [eq] at cap
  obtain ⟨den,prior,banks⟩ := direct full ready h
  rw [Direct,eq,den] at prior
  rw [eq] at banks
  have le : F ≤ finish F m n := by rw [HotSetup.finish_eq]; omega
  have src := InputBounds.input full t
  have budget := finish_bits src.rows src.cols cap h
  refine ⟨j,F,μ,eq.symm,entry,rows,exec,stage.segment,stage.law,?_⟩
  intro e he
  obtain ⟨out,time⟩ := stage.post e he
  have stable := out.returned.kept
  have saved : FlagBank.Before F s.mem e.state.mem := fun i lo hi => stable.old i (by omega) hi
  exact ⟨⟨out,banks.keep saved stable.bank le,prior.keep saved le budget le_rfl,
    hot_output full entry.low cap out.returned.result h,out.rows.hot,stable.old⟩,time⟩

/-- A cold request from the actual numerator-first array. -/
theorem Trial.cold_prices (o : Trial c h j F B t x us w s z)
    (hi : i < (listAt (basis B x) (cold c n)).length) :
    let g := (listAt (basis B x) (cold c n))[i]
    let p := rawAt z.mem ((z.mem 131).toNat + 2*i)
    let b := gateSize c h n (cvpBits B t).length
    p = GridFilter.fraction g ∧ Seed b p (decode g) ∧
    decode g ∈ GridSolve.positions (basis B x) (cold c n) ∧
    Prices b (finish F m n) (s.mem 210).toNat (GramRebase.current B t x n)
      (GramScale.rhs B t) (Twice.inputDen B t) (basis B x) p (decode g) := by
  intro g p b
  obtain ⟨eq,seed,mem⟩ := o.tables.lower.read i hi
  have wide : W (cvpBits B t).length ≤ b := (hotSize_le ..).2.1
  exact ⟨eq,seed.widen wide,mem,o.direct.quote (seed.toRaw.mono wide) _⟩

/-- Both shifted prices use the same *occurrence* of the hot array.
The scale of each materialized instance is read separately. -/
theorem Trial.hot_prices (o : Trial c h j F B t x us w s z)
    (hi : i < (listAt (basis B x) (CVP.Parameters.hot c n)).length) :
    let A := basis B x
    let g := (listAt A (CVP.Parameters.hot c n))[i]
    let p := rawAt z.mem ((z.mem 119).toNat + 2*i)
    let b := gateSize c h n (cvpBits B t).length
    let quote := fun (j a : ℕ) =>
      Prices b (finish F m n) a (readX z.mem j m n) (readV z.mem j m n)
        (z.mem (scaleAt j m n)) A p (decode g)
    p = GridFilter.fraction g ∧ Seed b p (decode g) ∧
    decode g ∈ GridSolve.positions A (CVP.Parameters.hot c n) ∧
    quote (z.mem 219).toNat (z.mem 233).toNat ∧ quote (z.mem 232).toNat (z.mem 234).toNat := by
  intro A g p b quote
  obtain ⟨eq,seed,mem⟩ := o.tables.upper.read i hi
  have wide : W (cvpBits B t).length ≤ b := (hotSize_le ..).2.1
  exact ⟨eq,seed.widen wide,mem,o.shifted.prices (seed.toRaw.mono wide) _⟩

theorem gate_rates {ρ δ : ℝ} (fit : Fits c ρ δ) (h : ℕ) :
    let b := gateSize c h
    HasRate b 0 ∧ HasRate (fun n L => layerFee (b n L)) 0 ∧
    HasRate (fun n L => layerRoom (b n L)) 0 ∧
    HasRate (fun n L => spineFee (b n L)) 0 ∧
    HasRate (fun n L => spineRoom (b n L)) 0 ∧
    HasRate (fun n L => cursorBits (b n L)) 0 := by
  have hb := gateSize_rate fit h
  exact ⟨hb,layerFee_rate hb,layerRoom_rate hb,spineFee_rate hb,spineRoom_rate hb,
    cursorBits_poly.rate hb⟩

#print axioms positions
#print axioms Trial.cold_prices
#print axioms Trial.hot_prices
#print axioms gate_rates

end CVPRelease.CachePrice
