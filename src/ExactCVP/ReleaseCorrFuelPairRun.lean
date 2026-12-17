import ExactCVP.ReleaseCorrFuelPair

/-! # The second index reuses the saved product and both bit counts -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (wordBound)
open Grid (entryBits)
open DenomRAM (addrLen)

variable {m n p a i j d k : ℕ} {A : Basis m n} {s : Memory} {W : Window}
  {P : Program} {v : State}

theorem switch_run (high : 257 < a) (limit : a ≤ W.hi) (index : j ≤ W.hi)
    (ptr : s 227 = (a:ℤ)) (idx : s 136 = (j:ℤ)) (cap : s 126 = (k:ℤ))
    (fit : k ≤ W.width) :
    Runs W (block switchOps) s 4 switchWrites
      (fun u => u 226 = (k:ℤ) ∧ u 212 = (a:ℤ) ∧ u 135 = (j:ℤ)) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word limit
  have wj : addressBits j ≤ (W.env 0).width := address_word index
  have wk : addressBits k ≤ (W.env 0).width :=
    (Setup.size_self k).trans (fit.trans (by simp [Window.env]; omega))
  refine Runs.block switchOps ?_ ?_ ?_
  · simp [switchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, idx, cap, wa, wj, wk,
      show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [switchOps, writesIn, Named.Op.lower, writeAddress, switchWrites]
  · simp [switchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ptr, idx, cap]

/-- Register 226 holds the first cap and 126 holds the second. The indices
may coincide. Register 135 advances to the second index, supplied in 136. -/
theorem pair_run (src : 257 < p) (high : 257 < a) (args : SelectArgs m n p d i s)
    (next : s 136 = (j:ℤ)) (data : WordsAt s p (Spec.basisFields A))
    (grid : GridRAM.Result A (p+2) a s)
    (hi : i < (GridRAM.output A).length) (hj : j < (GridRAM.output A).length) :
    let g := entryBits A
    Runs (gridWindow m n g p a d.size) pairText s (pairTicks m n g d.size) pairWrites
      (fun u => u 226 = (CleanList.cap A d (selected A i) : ℤ) ∧ Result A d (selected A j) u) := by
  intro g
  let W := gridWindow m n g p a d.size
  have limit : a + 2*GridRAM.count m n g ≤ W.hi := le_max_right ..
  have range : j < GridRAM.count m n g := hj.trans_eq (GridRAM.output_length A)
  have room : 256 < W.hi := by omega
  have top : a+2*j+1 < W.hi := by omega
  have wide : width m n g d.size (wordBound m n g) ≤ (W.env 0).width := by
    change W.width ≤ _
    simp [Window.env]
    omega
  unfold width at wide
  obtain ⟨pair,_,hy,val,_⟩ := selected_pair grid hj
  obtain ⟨wx,wy⟩ := GridRAM.term_fits (m := m) (n := n) (g := g) (Nat.le_of_lt_succ range)
  refine (left_run src high args data grid hi).seq ?_
  rintro r fr ⟨ptr,first⟩
  have idx := (fr 136 (by simp only [leftWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,mem_writes]; omega)).trans next
  refine (switch_run high (by omega : a ≤ W.hi) (by omega) ptr idx first.cap (cap_fits grid hi)).seq ?_
  rintro t keep ⟨saved,base,index⟩
  have same (b : ℕ) (h : a ≤ b) : t b = s b := by
    rw [keep b (by simp only [switchWrites,Finset.mem_insert,Finset.mem_singleton]; omega)]
    apply fr
    simp only [leftWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_writes]
    omega
  have cells : GridRAM.PairAt t (a+2*j) (GridRAM.term m n g j) :=
    ⟨(same _ (by omega)).trans pair.1,(same _ (by omega)).trans pair.2⟩
  refine (read_quotient_run high top base index cells (by omega) wx wy hy val).seq ?_
  rintro u clean ⟨second,fit⟩
  have parked (b : ℕ) (lo : 220 ≤ b) (hi : b ≤ 222) : u b = r b := by
    rw [clean _ (by rw [mem_quotient]; omega)]
    exact keep _ (by simp only [switchWrites,Finset.mem_insert,Finset.mem_singleton]; omega)
  have h : Measures A d (selected A j) u :=
    ⟨⟨(parked 220 le_rfl (by decide)).trans first.common.product,
      (parked 221 (by decide) (by decide)).trans first.common.length⟩,second,
     (parked 222 (by decide) le_rfl).trans first.depth⟩
  have size : (SquareQuery.common A).size ≤ 1 + m*n*g := common_size A
  apply (finish_run room h (by omega)).result
  intro z stay out
  exact ⟨(stay 226 (by decide)).trans ((clean 226 (by rw [mem_quotient]; omega)).trans saved),out⟩

theorem pair_placed (src : 257 < p) (high : 257 < a) (args : SelectArgs m n p d i v.mem)
    (next : v.mem 136 = (j:ℤ)) (data : WordsAt v.mem p (Spec.basisFields A))
    (grid : GridRAM.Result A (p+2) a v.mem)
    (hi : i < (GridRAM.output A).length) (hj : j < (GridRAM.output A).length)
    (live : v.halted = false) (here : At P v.pc (pairCode v.pc)) :
    let g := entryBits A
    let T := pairTime m n (inputLength A) d.size (addrLen p) (addrLen a) (addrLen v.pc)
    ∃ z k, Paid (gridWindow m n g p a d.size) pairText pairWrites P v z k ∧
      k ≤ pairTicks m n (inputLength A) d.size ∧ run P k v = PMF.pure z ∧
      z.pc = v.pc+169 ∧ z.halted = false ∧
      z.mem 226 = (CleanList.cap A d (selected A i) : ℤ) ∧
      z.mem 126 = (CleanList.cap A d (selected A j) : ℤ) ∧
      z.time ≤ v.time + T ∧ TapeRAM.PrefixSafe P v k T pairWrites ∧
      (∀ l ≤ k, ∀ b ∈ (run P l v).support, Kept v.mem b.mem) ∧
      ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro g T
  obtain ⟨_,k,path,cost,out,_,pre⟩ := pair_run src high args next data grid hi hj
  obtain ⟨z,hz,paid⟩ := place pair_regular path pre rfl live here
  have fit : g ≤ inputLength A := GridRAM.intrinsic A
  have small := cost.trans (pairTicks_mono fit)
  have time : z.time ≤ v.time + T := by
    apply paid.bound (gridWidth_mono fit) _ small
    rw [pair_size]
    exact gridAddr_bound v.pc 169 fit
  exact ⟨z,k,paid,small,paid.law,by rw [paid.pc,pair_size],paid.live,
    by rw [hz]; exact out.1,by rw [hz]; exact out.2.cap,time,paid.safe time,
    fun l hl b hb => pair_kept (paid.written.frame l hl b hb),paid.resume⟩

#print axioms pairTime
#print axioms pair_run
#print axioms pair_placed

end CVPRelease.CorrFuel
