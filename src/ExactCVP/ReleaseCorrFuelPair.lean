import ExactCVP.ReleaseCorrFuelGrid

/-! # Two arbitrary grid indices with one common product and depth count -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Regular wordBound)
open Grid (entryBits)
open DenomRAM (addrLen)

variable {m n p a i j d g e w k : ℕ} {A : Basis m n} {s u : Memory}
  {P : Program} {v z : State}

/-- Park the grid base, since the denominator pass reuses 212. -/
def leftText : Text := .seq (block (copy r[212] r[227])) selectText
def leftWrites : Finset ℕ := {22,227} ∪ writes

def switchOps : Ops :=
  [.const r[22] 0, .add r[226] r[126] r[22], .add r[212] r[227] r[22],
   .add r[135] r[136] r[22]]

def switchWrites : Finset ℕ := {22,226,212,135}
def pairText : Text :=
  .seq leftText (.seq (block switchOps) (.seq readQuotient (block finish)))

def pairCode (pc : ℕ) := GridRAM.image pairText pc
def pairWrites : Finset ℕ := leftWrites ∪ (switchWrites ∪ (quotientWrites ∪ {22,126}))

def pairTicks (m n g e : ℕ) :=
  2 + selectTicks m n g e + (4 + (quotientTicks (wordBound m n g) + 3 + 5))

def pairTime (m n w e r t c : ℕ) :=
  charge (gridWidth m n w e) (gridAddr m n w r t c 169) (pairTicks m n w e)

theorem pair_size : (lowered pairText).size = 169 := rfl
theorem pair_clean : RSA.Machine.Primitives.coinFree (lowered pairText) = true := rfl

theorem pair_regular : Regular pairText := by
  have l : Regular leftText :=
    Regular.seq (t := block (copy r[212] r[227])) ⟨fun _ => rfl, rfl⟩ select_regular
  have a : Regular (block switchOps) := ⟨fun _ => rfl, rfl⟩
  have b : Regular readQuotient := ⟨fun _ => rfl, rfl⟩
  have f : Regular (block finish) := ⟨fun _ => rfl, rfl⟩
  exact l.seq (a.seq (b.seq f))

theorem mem_pair {r : ℕ} : r ∈ pairWrites ↔
    r ∈ writes ∨ r = 135 ∨ r = 226 ∨ r = 227 := by
  simp only [pairWrites, leftWrites, switchWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_writes, mem_quotient]
  omega

theorem pair_kept (fr : SameOutside pairWrites s u) : Kept s u := by
  constructor <;> intros <;> apply fr <;> rw [mem_pair,mem_writes] <;> omega

theorem pairTicks_mono (h : g ≤ w) : pairTicks m n g e ≤ pairTicks m n w e := by
  have := GridRAM.word_mono (m := m) (n := n) h
  have := selectTicks_mono (m := m) (n := n) (e := e) h
  unfold pairTicks quotientTicks reduceTicks countTicks
  omega

theorem left_run (src : 257 < p) (high : 257 < a) (args : SelectArgs m n p d i s)
    (data : WordsAt s p (Spec.basisFields A)) (grid : GridRAM.Result A (p+2) a s)
    (hi : i < (GridRAM.output A).length) :
    let g := entryBits A
    Runs (gridWindow m n g p a d.size) leftText s
      (2+selectTicks m n g d.size) leftWrites
      (fun u => u 227 = (a:ℤ) ∧ Result A d (selected A i) u) := by
  intro g
  let W := gridWindow m n g p a d.size
  have limit : a + 2*GridRAM.count m n g ≤ W.hi := le_max_right ..
  have top : a ≤ W.hi := (Nat.le_add_right ..).trans limit
  have range := hi.trans_eq (GridRAM.output_length A)
  have endp : a+2*i+1 < a+2*GridRAM.count m n g := by unfold g; omega
  obtain ⟨pair,_,hy,val,_⟩ := selected_pair grid hi
  obtain ⟨wx,wy⟩ := GridRAM.term_fits (m := m) (n := n) (g := g) (Nat.le_of_lt_succ range)
  refine (copy_run r[212] r[227] (by omega : 256 < W.hi) (by decide) grid.args.dest
    (address_word top)).seq ?_
  intro v fr ptr
  change SameOutside {22,227} s v at fr
  have ar : SelectArgs m n p d i v :=
    ⟨⟨(fr 120 (by decide)).trans args.rows,(fr 121 (by decide)).trans args.cols,
      (fr 130 (by decide)).trans args.base⟩,(fr 131 (by decide)).trans args.depth,
      (fr 135 (by decide)).trans args.index⟩
  have input : WordsAt v p (Spec.basisFields A) :=
    fun r => (fr _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans (data r)
  have keep (r : ℕ) (h : a ≤ r) := fr r (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have pair' : GridRAM.PairAt v (a+2*i) (GridRAM.term m n g i) :=
    ⟨(keep _ (by omega)).trans pair.1,(keep _ (by omega)).trans pair.2⟩
  apply (select_kernel (W := W) src (le_max_left ..) high (endp.trans_le limit)
    le_rfl ar input ((fr 212 (by decide)).trans grid.args.dest) pair' wx wy hy val).result
  intro r same out
  exact ⟨(same 227 (by rw [mem_writes]; omega)).trans ptr,out⟩

theorem cap_fits (grid : GridRAM.Result A (p+2) a s)
    (hi : i < (GridRAM.output A).length) :
    CleanList.cap A d (selected A i) ≤ gridWidth m n (entryBits A) d.size := by
  obtain ⟨_,_,hy,val,_⟩ := selected_pair grid hi
  have range := hi.trans_eq (GridRAM.output_length A)
  obtain ⟨wx,wy⟩ := GridRAM.term_fits (m := m) (n := n) (g := entryBits A)
    (Nat.le_of_lt_succ range)
  let t := GridRAM.term m n (entryBits A) i
  have fit := (LinftySVP.Implementation.FractionNormalize.canonical_width (t.1:ℤ)
    (t.2:ℤ) (Int.natCast_pos.mpr hy) _ wx wy).1
  rw [Int.cast_natCast,Int.cast_natCast,val] at fit
  change (selected A i).num.natAbs.size ≤ _ at fit
  rw [cap_eq]
  have := common_size A
  unfold gridWidth width
  omega

#print axioms pairText
#print axioms pairCode
#print axioms pairTicks
#print axioms left_run
#print axioms cap_fits

end CVPRelease.CorrFuel
