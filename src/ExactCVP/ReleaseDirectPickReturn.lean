import ExactCVP.ReleaseDirectPickPrefix

/-! # The address and frame theorem for the 790-instruction list return -/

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

open ListReturn (Start layout digits time_mono measured)
open CleanSetup (Descriptor timeBound)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

variable {r : ℚ}

/-- Refine ListReturn.execute at its original locations, retaining the
exact start, end, gap and bank from the same charged consumer path. -/
theorem list_return (h : Start plan A t us raw a d r b q s)
    (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    let desc := layout plan A t us raw a d b q
    let xs := CleanList.survivors A t us raw plan.cap
    let out := Lists.finish A t r (CleanSetup.margin desc) d a us raw
    let endAt := CleanSetup.nextFree desc xs.length n
    ∃ z, Local H s z (ListReturn.price plan A t us raw a d b q s.pc) ∧ z.pc = s.pc+683 ∧
      z.mem 41 = (out.length:ℤ) ∧ z.mem 218 = (CleanSetup.dst desc xs.length n:ℤ) ∧
      Edge.TableAt z.mem (z.mem 218).toNat out.get ∧ TrimRAM.readRows n z.mem = out ∧
      z.mem 248 = (endAt:ℤ) ∧ Guest.Clean endAt z.mem ∧ Bank s.mem z.mem ∧
      (∀ i, 257 ≤ i → i < plan.free → z.mem i = s.mem i) := by
  intro desc xs out endAt
  unfold ListReturn.program at here
  obtain ⟨v,step,pc,free,src,len,tab,tail,high,bank⟩ :=
    correction h.entry h.clean h.live (Compile.placed_left here)
  have bounds := h.entry.bounds
  have room := plan.order m n us.length raw.length
  have base := bounds.high
  have le : xs.length ≤ raw.length := List.length_filterMap_le ..
  have top : plan.free ≤ desc.free := by
    change _ ≤ plan.stop m n us.length raw.length; omega
  have lay : CleanSetup.High desc xs.length m n := by
    refine ⟨h.matrix,h.target,base,bounds.matrixEnd.trans top,bounds.targetEnd.trans top,?_⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right n le) plan.free).trans
      (show plan.base n raw.length ≤ plan.stop m n us.length raw.length by omega)
  have pass := h.entry.args
  have operands : CleanSetup.Scoring desc (clearedX A t) (clearedV A t) v.mem :=
    ⟨(bank _ (by decide) (by decide) (by decide)).trans pass.rows,
      (bank _ (by decide) (by decide) (by decide)).trans pass.cols,
      (bank 122 (by decide) (by decide) (by decide)).trans pass.matrix,
      (bank 123 (by decide) (by decide) (by decide)).trans pass.target,
      (bank 130 (by decide) (by decide) (by decide)).trans h.allowance,
      (bank 131 (by decide) (by decide) (by decide)).trans h.depth,
      (bank 132 (by decide) (by decide) (by decide)).trans h.common,
      (bank 133 (by decide) (by decide) (by decide)).trans h.num,
      (bank 134 (by decide) (by decide) (by decide)).trans h.den,free,
      FlagBank.table h.entry.matrix h.matrix bounds.matrixEnd (fun i lo => high i (by omega)),
      fun i => (high _ ((Nat.le_succ 257).trans (h.target.trans (Nat.le_add_right ..)))
        ((Nat.add_lt_add_left i.isLt _).trans_le bounds.targetEnd)).trans (h.entry.target i)⟩
  have data := operands.input src len tab
  have right := Compile.placed_right here
  rw [CorrectionLoop.length,← pc] at right
  have eq : xs = CleanSetup.survivors desc A t r us raw := by
    unfold xs; rw [h.cap]; rfl
  obtain ⟨z,k,res,ans,readback,time⟩ := CleanSetup.consumer eq lay data
    (Represent.canonical A t) h.pos step.live right
  have bill := time.trans (Nat.add_le_add_left (time_mono desc _ _ _ le (measured data)) _)
  have act : Local H v z (timeBound desc raw.length m n (digits A t raw us plan.cap) (v.pc+381)) :=
    ⟨⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks res.supported res.phase.path.live).trans bill),
      res.phase.path.path⟩,bill,res.phase.path.live⟩
  rw [pc] at act
  have path : z.pc = v.pc+381 := res.phase.path.pc
  rw [CleanList.program_eq] at ans
  refine ⟨z,step.join act,path.trans (by rw [pc]),ans.count,ans.address,?_,readback,ans.next,?_,?_,?_⟩
  · rw [ans.address,Int.toNat_natCast];exact ans.dense
  · intro i hi
    have later : desc.free ≤ endAt := by
      unfold endAt; rw [CleanSetup.nextFree_eq];omega
    have ge := later.trans hi
    exact (res.outside le_rfl res.supported _ (by omega) (.inr hi)).trans (tail _ ge)
  · apply Bank.trans _ (clean_bank res le_rfl res.supported)
    intro i hi
    unfold Saved at hi
    exact bank i (by omega) (by omega) (by omega)
  · intro j lo hi
    exact (res.outside le_rfl res.supported _ (by omega) (.inl (hi.trans_le top))).trans
      (high j lo hi)


/-- A pure description of the inputs expected by the picker. No register
arithmetic is replaced by evaluation of this definition. -/
def returned (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) : Site :=
  let c := actual plan A d x y
  let desc := layout c A t us raw a d b q
  let count := (CleanList.survivors A t us raw c.cap).length
  ⟨CleanSetup.dst desc count n,plan.matrix,plan.target,CleanSetup.nextFree desc count n⟩

noncomputable def output (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) :=
  Lists.finish A t ((x:ℚ)/y) ((b:ℚ)/q) d a us raw

/-- Count and pointers are nonnegative casts, including when no row
survives. All three words refer to the same return. -/
structure ListExit (d : Site) (xs : List (Coeff n)) (z : Memory) : Prop where
  count : z 41 = (xs.length:ℤ)
  source : z 218 = (d.rows:ℤ)
  rows : TableAt z d.rows xs.get
  decoded : TrimRAM.readRows n z = xs
  free : z 248 = (d.free:ℤ)
  tail : Guest.Clean d.free z

structure Original (plan : Plan) (s z : Memory) : Prop where
  bank : Bank s z
  gap : z 257 = s 257
  high : FlagBank.Before plan.free s z

theorem list_execute (h : ListFuel.Start plan A t us raw p a d x y b q s)
    (site : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ z, Local H s z (ListFuel.price plan A t us raw p a d x y b q s.pc) ∧
      z.pc = s.pc+790 ∧ Original plan s.mem z.mem ∧
      ListExit (returned plan A t us raw a d x y b q) (output A t us raw a d x y b q) z.mem := by
  obtain ⟨v,first,pc,ready,pl,bank,keep⟩ := fuel_prefix h site
  obtain ⟨z,last,endAt,len,addr,data,eq,ptr,tail,regs,fr⟩ := list_return ready pl
  rw [pc] at last endAt
  rw [addr,Int.toNat_natCast] at data
  have high : 258 ≤ (actual plan A d x y).free := h.bounds.high
  exact ⟨z,first.join last,by omega,⟨bank.trans regs,
    (fr 257 le_rfl (by omega)).trans (keep 257 le_rfl),
    fun i lo hi => (fr i (by omega) hi).trans (keep i (by omega))⟩,
    len,addr,data,eq,ptr,tail⟩

#print axioms list_return
#print axioms list_execute

end CVPRelease.DirectPick
