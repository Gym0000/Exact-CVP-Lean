import ExactCVP.ReleaseFuelRateBatch

/-! # Effective addresses and the compiler's source bounds at every step -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered.Main (Window lowered)
open FinishRate (cells correctionCells address word stepPrice size_add size_mul size_self)
open CVP.Parameters (Cost HasRate)
open LinkRate (scale_rate const_rate mul_zero_rate)
open CorrSpace (Plan)

variable {H : Program} {s v u z : State} {i k w : ℕ} {c : Call}

/-- Per-instruction bit allowance. No list cardinality or dictionary
capacity occurs as a multiplier. -/
def operand (w : ℕ) := frontUnit w + word w + (16*w+104)*stepPrice w

theorem operand_rate {X : Cost} (h : HasRate X 0) :
    HasRate (fun n L => operand (X n L)) 0 :=
  ((frontUnit_rate h).add (FinishRate.word_rate h)).add
    (mul_zero_rate ((scale_rate 16 h).add (const_rate 104)) (FinishRate.stepPrice_rate h))

private theorem join {j cells : ℕ} (law : run H i s = PMF.pure v)
    (first : PrefixBounds H s i cells w) (last : PrefixBounds H v j cells w) :
    PrefixBounds H s (i+j) cells w :=
  first.append law (fun _ ht => (PMF.mem_support_pure_iff _ _).mp ht ▸ last)

private theorem word_big (w : ℕ) : 2*address w + 3 ≤ word w := by
  unfold word
  omega

private theorem word_le (w : ℕ) : word w ≤ operand w := by unfold operand; omega

private theorem corr_price {m n g b a : ℕ} (hm : m ≤ w) (hn : n ≤ w) (hg : g ≤ w)
    (hb : b ≤ w) (ha : a ≤ address w) :
    CorrPass.price m n g b a ≤ stepPrice w := by
  have le : CorrPass.wordWidth m n g b a ≤ word w := by
    unfold CorrPass.wordWidth word
    have := FinishRate.cleared_le hm hn hg
    gcongr
  unfold CorrPass.price Correction.price stepPrice
  rw [sq]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

section Suffix
variable {d : FinishRate.Call} {x y l m r : State} {j : ℕ}
  (sm : FinishRate.Small d.p d.A d.t d.us d.raw d.a d.d d.b d.q d.pc w)
  (path : FinishRate.Path d H s x y l m r z i j)

private theorem stop_le (d : FinishRate.Call) : d.stop ≤ d.endAt := by
  unfold FinishRate.Call.endAt
  rw [CleanSetup.nextFree_eq]
  exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

include sm path

private theorem copies :
    PrefixBounds H s (CorrSpace.ticks d.m d.n d.K) d.endAt (operand w) := by
  apply path.alloc.span.prefix.mono (stop_le d)
  have hm := sm.rows
  have hn := sm.cols
  have hw := (Correction.wire_words d.A d.t).cleared.trans
    (FinishRate.cleared_le hm hn sm.wire)
  have hv : CVP.ResidentPack.coeffWidth 0 d.us ≤ w :=
    Correction.coeff_le (fun _ => Nat.zero_le _) (CorrBatch.inputWidth_le.mp sm.coords).2
  have limit := (CorrSpace.address_le d.p d.m d.n d.K d.R d.pc).trans sm.space
  rw [path.site] at limit
  have := sm.cap
  have := sm.roots
  apply Nat.le_trans _ (word_le w)
  change CorrSpace.payload d.A d.t d.us + d.p.cap.size + d.R.size +
    (max d.stop (s.pc + (lowered CorrSpace.spaceText).size)).size + 2 ≤ word w
  unfold word address CorrSpace.payload FinishRate.Call.stop FinishRate.Call.R FinishRate.Call.K at *
  omega

private theorem selection : PrefixBounds H r j d.endAt (operand w) := by
  have pos : r.pc = d.pc+302 := by
    have ax : x.pc = s.pc+66 := path.alloc.pc
    rw [path.pass.pc,path.save.next,ax,path.site]
  have short : d.survivors.length ≤ d.raw.length := List.length_filterMap_le ..
  have width := ListReturn.measured path.clean.input
  have len := Nat.size_le_size short
  apply path.clean.phase.path.span.prefix.mono le_rfl
  apply (CleanSetup.word_bits ..).trans
  apply Nat.le_trans _ (word_le w)
  rw [pos,show d.pc+302+381 = d.pc+683 from rfl]
  have data : CleanSetup.width d.desc d.survivors.length d.m d.n
      (CleanSetup.dataWidth d.desc d.survivors.length d.m d.n r.mem) ≤ address w := by
    apply Nat.le_trans _ sm.clean_width
    simp only [CleanSetup.width,CleanSetup.gateWidth,ScoreRAM.scoreWidth,ScoreRAM.dotWidth,
      FinishRate.Call.desc,FinishRate.Call.survivors]
    gcongr
  have addr : CleanSetup.addressBudget d.desc d.survivors.length d.m d.n (d.pc+683)
      ≤ address w := by
    apply Nat.le_trans _ sm.clean_address
    unfold CleanSetup.addressBudget
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left len _) _) _) _
  unfold CleanSetup.wordBound
  have := word_big w
  omega

private theorem correction (cap : d.p.cap ≤ w) :
    PrefixBounds H y (CorrPass.prepTicks d.n+i) d.endAt (operand w) := by
  let e := y.pc
  let a := CorrPass.pointerBits d.cfg d.m d.n d.R e
  let b := CorrBatch.inputWidth d.raw d.us
  let g := (Spec.cvpBits d.A d.t).length
  let params := CorrPass.params d.cfg d.A d.t d.us d.raw e
  have pos : e = d.pc+68 := by
    have ax : x.pc = s.pc+66 := path.alloc.pc
    unfold e
    rw [path.save.next,ax,path.site]
  have ha : a ≤ address w := by unfold a; rw [pos]; exact sm.pointers
  have bnd : CorrPass.Bounds params g b a :=
    CorrPass.input_bounds path.pass.entry.raw.space e
  have step : CorrPass.price d.m d.n g b a ≤ stepPrice w :=
    corr_price sm.rows sm.cols sm.wire sm.coords ha
  have std : params.unit ≤ stepPrice w := bnd.copy_unit.trans step
  have paid : params.callPrice ≤ stepPrice w := by
    have addr : params.addr ≤ address w := bnd.addr.trans ha
    have cleared : Correction.clearedBits d.m d.n params.g ≤ Correction.clearedBits w w w :=
      FinishRate.cleared_le sm.rows sm.cols sm.wire
    have coord : params.v ≤ w := sm.coords
    have cp : params.cap ≤ w := cap
    have cb : params.cap.size ≤ w := sm.cap
    have le : Correction.width d.m d.n params.cap params.g params.v params.addr ≤ word w := by
      unfold Correction.width word address at *
      omega
    unfold CorrBatch.Params.callPrice Correction.price stepPrice
    rw [sq]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have prep : CorrPass.prepTime d.cfg d.m d.n d.R e ≤ (16*w+104)*stepPrice w := by
    have cost : (CorrPass.prepWindow d.cfg d.m d.R).unit (e+61) ≤
        CorrPass.price d.m d.n g b a :=
      CorrPass.unit_le (W := d.R.size) (CorrPass.prep_width d.cfg d.m d.n d.R e)
        (by unfold a CorrPass.pointerBits; omega)
    rw [CorrPass.prepTime,Nat.mul_comm]
    exact Nat.mul_le_mul (by have := sm.cols; omega) (cost.trans step)
  have pay : params.operandBound ≤ (16*w+104)*stepPrice w := by
    unfold CorrBatch.Params.operandBound
    rw [Nat.mul_comm params.unit]
    exact max_le (Nat.mul_le_mul (by omega) paid)
      (Nat.mul_le_mul (by have := sm.cols; omega) std)
  apply path.pass.frontier_bounds.mono _ ((max_le prep pay).trans (Nat.le_add_left ..))
  apply Nat.le_trans _ (stop_le d)
  have order := d.p.order d.m d.n d.K d.R
  simp only [CorrPass.frontier,FinishRate.Call.cfg,Plan.config,FinishRate.Call.stop,max_le_iff,FinishRate.Call.K] at order ⊢
  omega

private theorem suffix (cap : d.p.cap ≤ w) :
    PrefixBounds H s (FinishRate.ticks d i j) d.endAt (operand w) := by
  have top : 258 ≤ d.endAt :=
    (path.entry.bounds.high.trans ((Nat.le_add_right ..).trans (FinishRate.stop_eq ..).ge)).trans
      (stop_le d)
  have sb : d.stop.size ≤ 14*w+17 := sm.stop
  have saved := path.save.bounds.mono top
    (show d.stop.size+11 ≤ operand w by
      apply Nat.le_trans _ (word_le w)
      have h := word_big w
      unfold address at h
      omega)
  exact join path.alloc.law (copies sm path) (join path.save.run_eq saved
    (join path.pass.law (correction sm path cap) (selection sm path)))

end Suffix

/-- A bound for a source placed independently of the four old arrays.
The extra m*n addresses are from CorrFuel's library descriptor. -/
noncomputable def Call.limit (c : Call) := max (c.p+2+3*(c.m*c.n)) c.endAt

theorem Call.limit_eq (c : Call) (room : c.p+(Spec.basisFields c.A).length ≤ c.plan.free) :
    c.limit = c.endAt := by
  rw [Wire.basisFields_length] at room
  rw [Call.limit,max_eq_right]
  rw [c.cursor.1]
  unfold cells correctionCells
  omega

theorem Placed.bounds (h : Placed c H s z k) (sm : Small c w) (cap : c.cap ≤ w) :
    PrefixBounds H s k c.limit (operand w) := by
  obtain ⟨v,u,i,j,p,rfl⟩ := h.stages
  obtain ⟨x,y,l,m,r,t,b,stages,rfl⟩ := p.last.stages
  have final := (suffix (d := c.tail) sm.suffix stages cap).mono
    (show c.tail.endAt ≤ c.limit from le_max_right ..) le_rfl
  have hi : 258 ≤ c.limit := p.first.ready.high.trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (le_max_left ..)))
  have front := p.first.compute.paid
  have clock : v.time ≤ s.time + operand w := by
    have cost := p.first.compute.time
    have pay := sm.front
    have pc := p.first.ready.pc
    rw [Call.front,ListFuel.cost,pc] at pay
    exact cost.trans (Nat.add_le_add_left (((Nat.le_add_right ..).trans pay).trans
      (by unfold operand; omega)) _)
  have pre := Correction.paid_access front.law (front.spans _ le_rfl).prefix clock
  have post : u.time ≤ v.time + operand w := by
    have pay := sm.front
    rw [Call.front,ListFuel.cost] at pay
    exact p.first.install.paid.trans (Nat.add_le_add_left (((Nat.le_add_left ..).trans pay).trans
      (by unfold operand; omega)) _)
  have mid := Correction.paid_access p.first.install.run_eq p.first.install.bounds post
  exact join front.law ((Correction.prefix_of_access pre).mono (le_max_left ..) le_rfl)
    (join p.first.install.run_eq ((Correction.prefix_of_access mid).mono hi le_rfl) final)

#print axioms operand
#print axioms operand_rate
#print axioms Call.limit_eq
#print axioms Placed.bounds

end CVPRelease.FuelRate
