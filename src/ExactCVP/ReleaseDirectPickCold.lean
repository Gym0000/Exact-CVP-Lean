import ExactCVP.ReleaseDirectPickRefresh

/-! # Exact composition at the physical list return

The fast path uses the caller's surviving four instance words. The other
caller works for every ListFuel.Start, and writes those four words itself.
Both enter the same 145 instructions on the original list output.
-/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

open LinftySVP.Algorithm (run_add)

def direct (pc : ℕ) := ListFuel.program pc ++ program (pc+790)
def cold (pc : ℕ) := ListFuel.program pc ++ (refresh (pc+790) ++ program (pc+795))

theorem direct_length (pc : ℕ) : (direct pc).length = 935 := by
  rw [direct,List.length_append,ListFuel.length,length]

theorem cold_length (pc : ℕ) : (cold pc).length = 940 := by
  rw [cold,List.length_append,List.length_append,ListFuel.length,refresh_length,length]

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

variable {D : Site} {xs : List (Coeff n)} {w cost k : ℕ} {v e : State}

/-- The list exit v, picker entry e and final state z belong to a single
run. The only possible interposed instructions are the five refresh steps. -/
structure Chain (plan : Plan) (D : Site) (A : Basis m n) (t : Fin m → ℚ)
    (xs : List (Coeff n)) (w cost k : ℕ) (H : Program) (s v e z : State) : Prop where
  first : Local H s v cost
  listPC : v.pc = s.pc+790
  original : Original plan s.mem v.mem
  returnedList : ListExit D xs v.mem
  later : plan.free ≤ D.free
  between : (k = 0 ∧ v = e) ∨ (k = 5 ∧ Refresh D m n H v e)
  pick : Placed D A t xs w H e z

namespace Chain
variable (r : Chain plan D A t xs w cost k H s v e z)
include r

theorem entry : e.pc = s.pc+790+k := by
  rcases r.between with ⟨eq,h⟩ | ⟨eq,h⟩
  · rw [← h,r.listPC,eq]
  · rw [h.next,r.listPC,eq]

theorem exitPC : z.pc = s.pc+935+k := by
  rw [r.pick.paid.next,r.entry]
  omega

theorem path :
    ∃ j ≤ cost, run H j s = PMF.pure v ∧ run H (j+k) s = PMF.pure e ∧
      run H (j+k+ticks xs.length m n) s = PMF.pure z := by
  obtain ⟨j,le,first⟩ := r.first.run
  have mid : run H (j+k) s = PMF.pure e := by
    rcases r.between with ⟨eq,h⟩ | ⟨eq,h⟩
    · rw [eq,← h,Nat.add_zero,first]
    · rw [eq,run_add,first,PMF.pure_bind,h.run_eq]
  exact ⟨j,le,first,mid,by rw [run_add,mid,PMF.pure_bind,r.pick.paid.run_eq]⟩

theorem preserved :
    (∀ i, 257 ≤ i → i < D.free → z.mem i = v.mem i) ∧
    z.mem 257 = s.mem 257 ∧ FlagBank.Before plan.free s.mem z.mem ∧
    (∀ i, 140 ≤ i → i ≤ 199 → (k = 0 ∨ i < 165 ∨ 168 < i) → z.mem i = s.mem i) ∧
    Instance D m n z.mem := by
  have frame := r.pick.frame
  have bridge (i : ℕ) (hi : 140 ≤ i) (outside : k = 0 ∨ i < 165 ∨ 168 < i) :
      e.mem i = v.mem i := by
    rcases r.between with ⟨_,eq⟩ | ⟨eq,refresh⟩
    · rw [eq]
    · exact refresh.frame i (by rw [mem_refresh]; omega)
  have prior (i : ℕ) (lo : 257 ≤ i) (hi : i < D.free) : z.mem i = v.mem i := by
    have keep : z.mem i = e.mem i := by
      by_cases eq : i = 257
      · rw [eq,frame.gap]
      · exact frame.before i (by omega) (by omega)
    exact keep.trans (bridge i (by omega) (by omega))
  exact ⟨prior,(prior 257 le_rfl r.pick.input.bounds.high).trans r.original.gap,
    fun i lo hi => (prior i (by omega) (hi.trans_le r.later)).trans (r.original.high i lo hi),
    fun i lo hi out => (frame.bank i lo hi).trans ((bridge i lo out).trans
      (r.original.bank i (.inr ⟨lo,hi⟩))),frame.instance r.pick.input.args.toInstance⟩

/-- A direct specification in terms of the list read at the intermediate
CPU state. The picker itself uses 41 as a scratch word. -/
theorem physical :
    z.mem 215 = v.mem 41 ∧ z.mem 218 = v.mem 218 ∧ z.mem 248 = v.mem 248 ∧
    RowAt z.mem (z.mem 217).toNat (CleanList.choose A t (TrimRAM.readRows n v.mem)) ∧
    z.mem 225 = z.mem 217 + n ∧ Guest.Clean (z.mem 225).toNat z.mem := by
  have pick := r.pick.result
  have old := r.returnedList
  rw [old.decoded]
  exact ⟨pick.count.trans old.count.symm,
    r.pick.frame.source.trans (r.pick.input.args.source.trans old.source.symm),
    r.pick.frame.free.trans (r.pick.input.args.free.trans old.free.symm),
    pick.answer,pick.endpoints.2.1,pick.clean⟩

end Chain

/-- With a preexisting instance descriptor there is no adapter at all. -/
theorem direct_execute (h : ListFuel.Start plan A t us raw p a d x y b q s)
    (inst : Instance (returned plan A t us raw a d x y b q) m n s.mem)
    (site : Guest.Placed H s.pc (direct s.pc)) :
    let D := returned plan A t us raw a d x y b q
    let xs := output A t us raw a d x y b q
    let w := digits plan A t us raw d x y
    let cost := ListFuel.price plan A t us raw p a d x y b q s.pc
    ∃ v z, Chain plan D A t xs w cost 0 H s v v z ∧
      Local H s z (cost + price D xs.length m n w (s.pc+790)) ∧ z.pc = s.pc+935 := by
  intro D xs w cost
  unfold direct at site
  obtain ⟨v,r,pc,fr,ret⟩ := list_execute h (Compile.placed_left site)
  have last := Compile.placed_right site
  rw [ListFuel.length,← pc] at last
  have data := (ready h fr ret).input (fr.instance inst)
  obtain ⟨z,pick⟩ := placed data (output_fit plan A t us raw a d x y b q) r.live last
  obtain ⟨_,le,_,hi⟩ := returned_layout h
  have path := pick.localRun
  rw [pc] at path
  exact ⟨v,z,⟨r,pc,fr,ret,le.trans hi,.inl ⟨rfl,rfl⟩,pick⟩,r.join path,
    by rw [pick.paid.next,pc]⟩

/-- No additional bank, workspace, positivity, or geometry precondition.
The transfer starts at the return PC of the original ListFuel program. -/
theorem cold_execute (h : ListFuel.Start plan A t us raw p a d x y b q s)
    (site : Guest.Placed H s.pc (cold s.pc)) :
    let D := returned plan A t us raw a d x y b q
    let xs := output A t us raw a d x y b q
    let w := digits plan A t us raw d x y
    let cost := ListFuel.price plan A t us raw p a d x y b q s.pc
    ∃ v e z, Chain plan D A t xs w cost 5 H s v e z ∧
      Local H s z (cost + refreshPrice D m n + price D xs.length m n w (s.pc+795)) ∧
      z.pc = s.pc+940 := by
  intro D xs w cost
  unfold cold at site
  obtain ⟨v,r,pc,fr,ret⟩ := list_execute h (Compile.placed_left site)
  have next := Compile.placed_right site
  rw [ListFuel.length,← pc] at next
  obtain ⟨e,move,charge,data⟩ := install (ready h fr ret) r.live (Compile.placed_left next)
  have last := Compile.placed_right next
  have atPick : e.pc = s.pc+795 := by rw [move.next,pc]
  rw [refresh_length,← move.next,← atPick] at last
  obtain ⟨z,pick⟩ := placed data (output_fit plan A t us raw a d x y b q) charge.live last
  obtain ⟨_,le,_,hi⟩ := returned_layout h
  have path := pick.localRun
  rw [atPick] at path
  exact ⟨v,e,z,⟨r,pc,fr,ret,le.trans hi,.inr ⟨rfl,move⟩,pick⟩,(r.join charge).join path,
    by rw [pick.paid.next,atPick]⟩

#print axioms direct
#print axioms cold
#print axioms Chain.path
#print axioms Chain.preserved
#print axioms Chain.physical
#print axioms direct_execute
#print axioms cold_execute

end CVPRelease.DirectPick
