import ExactCVP.ReleaseAuxRowsPrice

/-! # Placed call boundaries, access observations and changed-word bounds -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open PickRow (Return)
open ShearRAM (DataBound flow)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}
variable {W : Window} {k l : ℕ} {t : State} {E : Finset ℕ} {b : Text}

/-- A concrete section of the host path, with data bounds independent
of the absolute addresses in its jump instructions. -/
structure SectionRun (W : Window) (P : Program) (s z : State) (k : ℕ) : Prop where
  run_eq : run P k s = PMF.pure z
  data : DataBound W P s k

theorem SectionRun.join (a : SectionRun W P s t k) (b : SectionRun W P t z l) :
    SectionRun W P s z (k+l) := by
  refine ⟨by rw [LinftySVP.Algorithm.run_add, a.run_eq, PMF.pure_bind, b.run_eq], ?_, ?_⟩
  · intro i hi x hx
    by_cases early : i < k
    · exact a.data.operands i early x hx
    rw [← Nat.add_sub_of_le (Nat.le_of_not_lt early), LinftySVP.Algorithm.run_add,
      a.run_eq, PMF.pure_bind] at hx
    exact b.data.operands _ (by omega) x hx
  · intro i hi x hx p
    by_cases early : i ≤ k
    · exact a.data.changed i early x hx p
    rw [← Nat.add_sub_of_le (by omega : k ≤ i), LinftySVP.Algorithm.run_add,
      a.run_eq, PMF.pure_bind] at hx
    rcases b.data.changed (i-k) (by omega) x hx p with eq | small
    · rw [eq]
      exact a.data.changed k le_rfl t (by rw [a.run_eq, PMF.mem_support_pure_iff]) p
    · exact .inr small

theorem checked {a : ℕ} (h : Return W b s z k E)
    (site : At P s.pc (fragment ctl (lowered b) s.pc))
    (pure : coinFree (lowered b) = true) (size : (lowered b).size ≤ 256)
    (high : 256 < W.hi) (pos : 0 < a)
    (test : flow a (lowered b).size 0 (CenterRAM.image b) = true) :
    SectionRun W P s z k := by
  have paid := h.charge pure le_rfl le_rfl site
  obtain ⟨_,_,tr,_⟩ := paid.trace
  exact ⟨paid.returned, ShearRAM.data_bound pure (size.trans high.le) pos test
    h.steps h.start site tr⟩

theorem checked_matrix {a : ShearMatrixRAM.Request}
    (layout : ShearMatrixRAM.Layout a W)
    (h : Return W ShearMatrixRAM.text s z (ShearMatrixRAM.ticks a) (ShearMatrixRAM.writes a))
    (log : ShearMatrixRAM.Trace W ShearMatrixRAM.text s.mem z.mem
      (ShearMatrixRAM.ticks a) (ShearMatrixRAM.writes a) (ShearMatrixRAM.schedule a)
        (ShearMatrixRAM.rounds a))
    (site : At P s.pc (ShearMatrixRAM.code s.pc)) :
    SectionRun W P s z (ShearMatrixRAM.ticks a) := by
  have paid := h.charge ShearMatrixRAM.clean le_rfl le_rfl site
  obtain ⟨_,_,tr,_⟩ := paid.trace
  exact ⟨paid.returned, ShearMatrixRAM.data_bound layout h.start log site tr⟩

/-- The log describes fetched instructions in P. It contains no indirect
loads at this rank. In particular no tagged source is consumed. -/
def Subruns (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (P : Program) (s z : State) (k : ℕ) : Prop :=
  let n := 15*d+r
  let a := request d r q.J F
  let L := ShearMatrixRAM.ticks a
  ∃ x y b e i l t f,
    k = i + (L + (l + (t+f))) ∧
    run P i s = PMF.pure x ∧ x.pc = s.pc+9 ∧
    At P x.pc (ShearMatrixRAM.code x.pc) ∧ ShearMatrixRAM.Input a x.mem ∧
    run P L x = PMF.pure y ∧ y.pc = s.pc+82 ∧
    Chunks.Follows P x (ShearMatrixRAM.schedule a) ∧
    (ShearMatrixRAM.schedule a).countP ShearMatrixRAM.isLoad = 0 ∧
    WordsAt y.mem F (zm (Shear.T q.M q.J)) ∧
    run P l y = PMF.pure b ∧ b.pc = s.pc+88 ∧
    At P b.pc (fragment ctl (lowered batchText) b.pc) ∧
    CacheLeaf.RowsInput C q (ptr n c src F) b.mem ∧
    run P t b = PMF.pure e ∧ e.pc = s.pc+219 ∧
    Scanned C q src F e.mem ∧ run P f e = PMF.pure z

theorem Calls.physical (h : Calls C q src F s z k) (hd : d = 0)
    (high : 257 < F) (site : At P s.pc (image s.pc)) :
    SectionRun (machineWindow C q F) P s z k ∧ Subruns C q src F P s z k := by
  obtain ⟨x,y,b,e,i,l,t,f,eq,r₁,entry,r₂,log,out,r₃,data,r₄,scanned,r₅,_⟩ := h
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := placement site
  have px : x.pc = s.pc+9 := r₁.pc
  have py : y.pc = s.pc+82 := by rw [r₂.pc, px, ShearMatrixRAM.text_size]
  have pb : b.pc = s.pc+88 := by rw [r₃.pc, py]; rfl
  have pe : e.pc = s.pc+219 := by rw [r₄.pc, pb, ShearRAM.batch_size]
  rw [← px] at p₂
  rw [← py] at p₃
  rw [← pb] at p₄
  rw [← pe] at p₅
  have layout := matrix_layout (r := r) (J := q.J) (w := CacheLeaf.shearBits C q)
    (c := c) hd high
  have a₁ := checked r₁ p₁ rfl (by decide) layout.room (by decide : 0 < 9) rfl
  have a₂ := checked_matrix layout r₂ log p₂
  have a₃ := checked r₃ p₃ rfl (by decide) layout.room (by decide : 0 < 6) rfl
  have a₄ := checked r₄ p₄ ShearRAM.batch_clean (by rw [ShearRAM.batch_size]; decide)
    layout.room (by decide : 0 < 28) ShearRAM.batch_flow
  have a₅ := checked r₅ p₅ rfl (by decide) layout.room (by decide : 0 < 2) rfl
  refine ⟨eq.symm ▸ a₁.join (a₂.join (a₃.join (a₄.join a₅))),
    x,y,b,e,i,l,t,f,eq,a₁.run_eq,px,p₂,entry,a₂.run_eq,py,
    log.observed P x rfl r₂.start p₂,?_,square hd out.output,
    a₃.run_eq,pb,p₄,data,a₄.run_eq,pe,scanned,a₅.run_eq⟩
  rw [ShearMatrixRAM.load_count, area_zero hd]

#print axioms SectionRun.join
#print axioms checked
#print axioms checked_matrix
#print axioms Calls.physical

end CVPRelease.AuxRows
