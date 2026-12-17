import ExactCVP.ReleaseCorrectionLoop
import ExactCVP.ReleaseCleanSetup

/-!
# A complete charged list postprocessor, from raw roots and moves

The caller retains both original high arrays and every earlier table.
The upper bound uses the number of incoming roots and the width of the
incoming coefficient lists even if no candidate survives.
-/
namespace CVPRelease.ListReturn
open LinftySVP.Algorithm (State Program Memory bits)
open FlagImage (Local)
open Spec (Basis Coeff)
open CorrSpace (Plan Entry)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)
open CleanSetup (Descriptor timeBound dataWidth)

variable {m n d a w i l j p : ℕ} {H : Program} {s v z : State} {u : Memory}
    {A : Basis m n} {t : Fin m → ℚ} {raw us ys : List (Coeff n)}
    {b q : ℤ} {r : ℚ} {plan : Plan} {D : Descriptor}

def program (pc : ℕ) := CorrectionLoop.program pc ++ CleanSetup.program (pc+302)

theorem length (pc : ℕ) : (program pc).length = 683 := by
  rw [program,List.length_append,CorrectionLoop.length,CleanSetup.program_length]

def layout (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (b q : ℤ) : Descriptor :=
  ⟨plan.matrix,plan.target,plan.free,plan.stop m n us.length raw.length,
    a,d,denominator A t,b,q⟩

def digits (A : Basis m n) (t : Fin m → ℚ) (raw us : List (Coeff n)) (cap : ℕ) :=
  ScoreRAM.wireWidth A t (CorrBatch.inputWidth raw us + (2*cap+1).size)

def price (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (b q : ℤ) (pc : ℕ) :=
  CorrectionLoop.price plan A t us raw pc +
    timeBound (layout plan A t us raw a d b q) raw.length m n
      (digits A t raw us plan.cap) (pc+683)

theorem table_width {x : Split.IntTable m n} (h : Edge.TableAt u p x)
    (fit : Edge.FitsTable w x) (mem : i ∈ rg p (m*n)) : bits (u i) ≤ w := by
  rw [mem_rg] at mem
  let r : Fin (m*n) := ⟨i-p,by omega⟩
  have read := Edge.tableAt_iff_flat.mp h r
  rw [show p+r.val = i by unfold r;dsimp;omega] at read
  rw [read]
  exact fit _ _

theorem measured (data : CleanSetup.Input D (clearedX A t) (clearedV A t)
    (CleanList.survivors A t us raw a) u) :
    dataWidth D (CleanList.survivors A t us raw a).length m n u ≤ digits A t raw us a := by
  have bounds := ScoreRAM.cleared_bits A t (CorrBatch.inputWidth raw us + (2*a+1).size)
  unfold dataWidth Represent.dataWidth
  apply Finset.sup_le
  intro i hi
  simp only [Represent.sources,Finset.mem_union,CleanSetup.bases] at hi
  rcases hi with (hx|ht)|hs
  · exact table_width data.matrix bounds.1 hx
  · rw [mem_rg] at ht
    let f : Fin m := ⟨i-D.target,by omega⟩
    have eq := data.target f
    rw [show D.target+f.val = i by unfold f;dsimp;omega] at eq
    rw [eq];exact bounds.2 _
  · refine table_width data.source ?_ hs
    exact ScoreRAM.list_fit A t (CorrPass.coordinate_width A t us raw a).2

theorem time_mono (D : Descriptor) (m n pc : ℕ) (hj : i ≤ j) (hw : w ≤ l) :
    timeBound D i m n w pc ≤ timeBound D j m n l pc := by
  have := Nat.size_le_size hj
  simp only [timeBound,CleanSetup.rate,CleanSetup.limitTicks,ParityKeys.priceFor,
    CleanSetup.width,CleanSetup.gateWidth,ScoreRAM.scoreWidth,ScoreRAM.dotWidth,CleanSetup.addressBudget]
  gcongr

structure Start (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (r : ℚ) (b q : ℤ) (s : State) : Prop where
  entry : Entry plan A t us raw s.mem
  matrix : 258 ≤ plan.matrix
  target : 258 ≤ plan.target
  cap : plan.cap = CleanList.cap A d r
  allowance : s.mem 130 = (a:ℤ)
  depth : s.mem 131 = (d:ℤ)
  common : s.mem 132 = (denominator A t:ℤ)
  num : s.mem 133 = b
  den : s.mem 134 = q
  pos : 0 < q
  clean : Guest.Clean plan.free s.mem
  live : s.halted = false

theorem execute (h : Start plan A t us raw a d r b q s)
    (here : Guest.Placed H s.pc (program s.pc)) :
    let desc := layout plan A t us raw a d b q
    let xs := CleanList.survivors A t us raw plan.cap
    let out := Lists.finish A t r (CleanSetup.margin desc) d a us raw
    let endAt := CleanSetup.nextFree desc xs.length n
    ∃ z, Local H s z (price plan A t us raw a d b q s.pc) ∧ z.pc = s.pc+683 ∧
      z.mem 41 = (out.length:ℤ) ∧ z.mem 218 = (CleanSetup.dst desc xs.length n:ℤ) ∧
      Edge.TableAt z.mem (z.mem 218).toNat out.get ∧ TrimRAM.readRows n z.mem = out ∧
      z.mem 248 = (endAt:ℤ) ∧ Guest.Clean endAt z.mem ∧ FlagBank.Before plan.free s.mem z.mem := by
  intro desc xs out endAt
  unfold program at here
  obtain ⟨v,step,pc,free,src,len,tab,tail,high,bank⟩ :=
    CorrectionLoop.execute h.entry h.clean h.live (Compile.placed_left here)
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
      FlagBank.table h.entry.matrix h.matrix bounds.matrixEnd high,
      fun i => (high _ (h.target.trans (Nat.le_add_right ..))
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
  refine ⟨z,step.join act,path.trans (by rw [pc]),ans.count,ans.address,?_,readback,ans.next,?_,?_⟩
  · rw [ans.address,Int.toNat_natCast];exact ans.dense
  · intro i hi
    have later : desc.free ≤ endAt := by
      unfold endAt; rw [CleanSetup.nextFree_eq];omega
    have ge := later.trans hi
    exact (res.outside le_rfl res.supported _ (by omega) (.inr hi)).trans (tail _ ge)
  · intro j lo hi
    exact (res.outside le_rfl res.supported _ (by omega) (.inl (hi.trans_le top))).trans
      (high j lo hi)

#print axioms program
#print axioms length
#print axioms measured
#print axioms execute
end CVPRelease.ListReturn
