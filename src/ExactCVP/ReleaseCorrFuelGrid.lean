import ExactCVP.ReleaseCorrFuelSelect

/-! # The cost of selection from the actual grid, in original input bits -/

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

variable {m n p a g w i d e k : ℕ} {A : Basis m n} {s u : Memory}
  {P : Program} {v z : State}

def gridWidth (m n g e : ℕ) := width m n g e (wordBound m n g)
def selectTicks (m n g e : ℕ) := ticks m n g e (wordBound m n g) + 3

def gridWindow (m n g p a e : ℕ) : Window :=
  DenomRAM.window (max (p+2+3*(m*n)) (a+2*GridRAM.count m n g)) (gridWidth m n g e)

def gridAddr (m n w r t c L : ℕ) :=
  r+3*(m*n)+t+2*GridRAM.count m n w+c+L+5

def selectTime (m n w e r t c : ℕ) :=
  charge (gridWidth m n w e) (gridAddr m n w r t c 105) (selectTicks m n w e)

theorem gridWidth_mono (h : g ≤ w) : gridWidth m n g e ≤ gridWidth m n w e := by
  have := GridRAM.word_mono (m := m) (n := n) h
  unfold gridWidth width
  gcongr

theorem selectTicks_mono (h : g ≤ w) : selectTicks m n g e ≤ selectTicks m n w e := by
  have := GridRAM.word_mono (m := m) (n := n) h
  unfold selectTicks
  rw [ticks_eq,ticks_eq]
  gcongr

theorem gridAddr_bound (pc L : ℕ) (fit : g ≤ w) :
    addrLen (max (gridWindow m n g p a e).hi (pc+L)) ≤
      gridAddr m n w (addrLen p) (addrLen a) (addrLen pc) L := by
  apply (GridRAM.addr_max ..).trans
  apply (Nat.add_le_add (GridRAM.addr_max ..) (GridRAM.addr_plus pc L)).trans
  change addrLen (p+2+3*(m*n)) + addrLen (a+2*GridRAM.count m n g) + _ ≤ _
  rw [Nat.add_assoc p]
  have := GridRAM.addr_plus p (2+3*(m*n))
  have := GridRAM.addr_plus a (2*GridRAM.count m n g)
  have := GridRAM.count_mono (m := m) (n := n) fit
  unfold gridAddr
  omega

/-- The selection contract keeps the entire grid, including pairs not
chosen, in place for later trials. The result is also indexed by the
actual quotient read from the incoming memory. -/
structure Selected (A : Basis m n) (p a d i : ℕ) (s u : Memory) : Prop where
  out : Result A d (selected A i) u
  read : GridRAM.pairValue s a i = selected A i
  positive : 0 < selected A i
  input : WordsAt u p (Spec.basisFields A)
  grid : WordsAt u a (GridRAM.pack (GridRAM.output A))
  cap : u 126 = (CleanList.cap A d (GridRAM.pairValue s a i) : ℤ)
  preserve : Kept s u

theorem grid_run (src : 257 < p) (high : 257 < a) (args : SelectArgs m n p d i s)
    (data : WordsAt s p (Spec.basisFields A)) (grid : GridRAM.Result A (p+2) a s)
    (hi : i < (GridRAM.output A).length) :
    Runs (gridWindow m n (entryBits A) p a d.size) selectText s
      (selectTicks m n (entryBits A) d.size) writes (Selected A p a d i s) := by
  have range := hi.trans_eq (GridRAM.output_length A)
  have top : a+2*i+1 < a+2*GridRAM.count m n (entryBits A) := by omega
  obtain ⟨pair,hx,hy,val,read⟩ := selected_pair grid hi
  obtain ⟨wx,wy⟩ := GridRAM.term_fits (m := m) (n := n) (g := entryBits A)
    (Nat.le_of_lt_succ range)
  have path := select_kernel (W := gridWindow m n (entryBits A) p a d.size) src
    (le_max_left ..) high (top.trans_le (le_max_right ..)) le_rfl args data grid.args.dest
    pair wx wy hy val
  apply path.result
  intro u fr out
  have pos : 0 < selected A i := by rw [← val]; positivity
  have keep := kept fr
  exact ⟨out,read,pos,keep.words src.le data,keep.words high.le grid.table,
    by rw [read]; exact out.cap,keep⟩

theorem grid_fetch (high : 257 < a) (args : SelectArgs m n p d i v.mem)
    (grid : GridRAM.Result A (p+2) a v.mem) (hi : i < (GridRAM.output A).length)
    (live : v.halted = false) (here : At P v.pc (selectCode v.pc)) :
    let t := GridRAM.term m n (entryBits A) i
    Chunks.Follows P v (pickLog a i t.1 t.2) := by
  have start : At P v.pc (GridRAM.image (block pick) v.pc) :=
    here.first.first.first.first
  exact pick_observed high grid.args.dest args.index (selected_pair grid hi).1 P v rfl live start

theorem grid_placed (src : 257 < p) (high : 257 < a) (args : SelectArgs m n p d i v.mem)
    (data : WordsAt v.mem p (Spec.basisFields A)) (grid : GridRAM.Result A (p+2) a v.mem)
    (hi : i < (GridRAM.output A).length) (live : v.halted = false)
    (here : At P v.pc (selectCode v.pc)) :
    let g := entryBits A
    let t := GridRAM.term m n g i
    let T := selectTime m n (inputLength A) d.size (addrLen p) (addrLen a) (addrLen v.pc)
    ∃ z k, Paid (gridWindow m n g p a d.size) selectText writes P v z k ∧
      k ≤ selectTicks m n g d.size ∧ Selected A p a d i v.mem z.mem ∧
      Chunks.Follows P v (pickLog a i t.1 t.2) ∧ run P k v = PMF.pure z ∧
      z.pc = v.pc+105 ∧ z.halted = false ∧ z.time ≤ v.time + T ∧
      TapeRAM.PrefixSafe P v k T writes ∧ ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro g t T
  obtain ⟨_,k,path,cost,out,_,pre⟩ := grid_run src high args data grid hi
  obtain ⟨z,hz,paid⟩ := place select_regular path pre rfl live here
  have fit : g ≤ inputLength A := GridRAM.intrinsic A
  have time : z.time ≤ v.time + T := by
    apply paid.bound (gridWidth_mono fit) _ (cost.trans (selectTicks_mono fit))
    rw [select_size]
    exact gridAddr_bound v.pc 105 fit
  exact ⟨z,k,paid,cost,hz.symm ▸ out,grid_fetch high args grid hi live here,paid.law,
    by rw [paid.pc,select_size],paid.live,time,paid.safe time,paid.resume⟩

#print axioms gridWindow
#print axioms selectTicks
#print axioms selectTime
#print axioms grid_run
#print axioms grid_fetch
#print axioms grid_placed

end CVPRelease.CorrFuel
