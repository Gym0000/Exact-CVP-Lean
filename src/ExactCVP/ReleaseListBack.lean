import ExactCVP.ReleaseListRoot

/-! # Paid continuation after an arbitrary supported raw forest -/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data Kept Back)
open SpineLaw (Rows)
open Spec (Coeff)
open CVPRelease.Flow (Exit)

variable {m n H B F extra limit work w : ℕ} {D : Data m n} {s u v z : State} {P : Program}
    {raw : Rows n}

noncomputable def issued (D : Data m n) :=
  GridArgs.listCall D.A D.t (variance D) ((D.b:ℚ)/D.q) RecPlan.fair D.d D.a
    (ForestInput.count n 4) D.us

theorem variance_eq (D : Data m n) : variance D = (D.x:ℚ)/D.y := by
  simp [variance,seed,SpineRise.ratio]

theorem issued_eq (D : Data m n) : (rawLaw D).map D.out = issued D := by
  have eq : D.out = CleanList.programByIds D.A D.t (variance D) ((D.b:ℚ)/D.q) D.d D.a D.us := by
    funext rs
    rw [CleanList.programByIds_eq,CleanList.program_eq,variance_eq]
    rfl
  rw [eq,issued,GridArgs.listCall,PMF.monad_map_eq_map]
  rfl

theorem solved_eq (D : Data m n) :
    (rawLaw D).map D.answer = (issued D).map (CleanList.choose D.A D.t) := by
  rw [← issued_eq,PMF.map_comp]
  exact congrArg (fun f => (rawLaw D).map f) (funext fun rs =>
    (DirectPick.choose_output D.A D.t D.us rs D.a D.d D.x D.y D.b D.q).symm)

theorem answer_fits (D : Data m n) (B F : ℕ) (rs : Rows n) :
    Edge.Fits (D.digits B F rs) (D.answer rs) := by
  have eq : D.answer rs = CleanList.choose D.A D.t (D.out rs) :=
    (DirectPick.choose_output D.A D.t D.us rs D.a D.d D.x D.y D.b D.q).symm
  rw [eq]
  by_cases h : D.out rs = []
  · rw [h,CleanList.choose_nil];exact DirectPick.zero_fit
  obtain ⟨_,i,hi,_⟩ := CleanList.choose_first D.A D.t h
  obtain ⟨j,e⟩ := List.mem_iff_get.mp (List.mem_of_getElem? hi)
  rw [← e]
  exact (DirectPick.output_fit (D.plan B F) D.A D.t D.us rs D.a D.d D.x D.y D.b D.q).rows j

structure Table (H limit : ℕ) (s : State) (xs : Rows n) (z : State) : Prop where
  pc : z.pc = s.pc+10373
  live : z.halted = false
  prior : Kept H s.mem z.mem
  count : z.mem 41 = (xs.length:ℤ)
  data : ∃ R G : ℕ, z.mem 218 = (R:ℤ) ∧ z.mem 248 = (G:ℤ) ∧
    H+14 ≤ R ∧ 265 ≤ R ∧ R + xs.length*n ≤ G ∧ G ≤ limit ∧
    Edge.TableAt z.mem R xs.get ∧ Guest.Clean G z.mem
  read : TrimRAM.readRows n z.mem = xs

structure Winner (H limit w : ℕ) (s : State) (row : Coeff n) (z : State) : Prop where
  pc : z.pc = s.pc+10523
  live : z.halted = false
  prior : Kept H s.mem z.mem
  data : ∃ R G : ℕ, z.mem 217 = (R:ℤ) ∧ z.mem 225 = (G:ℤ) ∧
    H+14 ≤ R ∧ 265 ≤ R ∧ R+n = G ∧ G ≤ limit ∧
    Edge.RowAt z.mem R row ∧ Edge.Fits w row ∧ Guest.Clean G z.mem

def HotFee (D : Data m n) (H extra limit work pc : ℕ) : Prop :=
  ∀ raw ∈ (rawLaw D).support, ∀ B F, H+14 ≤ B → B + raw.length*n ≤ F → F ≤ H+extra →
    D.hotCost B F raw H (pc+9537) ≤ work ∧ (D.site B F raw).free ≤ limit

def ColdFee (D : Data m n) (H extra limit work w pc : ℕ) : Prop :=
  ∀ raw ∈ (rawLaw D).support, ∀ B F, H+14 ≤ B → B + raw.length*n ≤ F → F ≤ H+extra →
    D.coldCost B F raw H (pc+9537) ≤ work ∧
      DirectPick.finish (D.site B F raw) (D.out raw).length n ≤ limit ∧ D.digits B F raw ≤ w

theorem table (res : Rooted D H extra s raw u) (mem : raw ∈ (rawLaw D).support)
    (fee : HotFee D H extra limit work s.pc) (site : Guest.Placed P u.pc (RootReturn.hot u.pc)) :
    ∃ z, Local P u z work ∧ Table H limit s (D.out raw) z := by
  obtain ⟨b,f,ceiling,back⟩ := res.give
  obtain ⟨v,z,call⟩ := RootReturn.hot_execute back site
  obtain ⟨le,cap⟩ := fee _ mem b f back.base back.used ceiling
  obtain ⟨space,lo,hi,_⟩ := DirectPick.returned_layout call.adapter.start
  have old : Kept H s.mem z.mem := res.prior.seq call.high
    ((Nat.le_add_right H 14).trans back.high)
  rw [← res.pc] at le
  have out := call.result
  exact ⟨z,DirectPick.local_mono call.paid le,by rw [call.pc,res.pc],call.paid.live,old,
    out.count,⟨_,_,out.source,out.free,back.high.trans lo,hi,space.rowsEnd,cap,out.rows,out.tail⟩,
    out.decoded⟩

theorem winner (res : Rooted D H extra s raw u) (mem : raw ∈ (rawLaw D).support)
    (fee : ColdFee D H extra limit work w s.pc)
    (site : Guest.Placed P u.pc (RootReturn.cold u.pc)) :
    ∃ z, Local P u z work ∧ Winner H limit w s (D.answer raw) z := by
  obtain ⟨b,f,ceiling,back⟩ := res.give
  obtain ⟨v,l,e,z,call⟩ := RootReturn.cold_execute back site
  obtain ⟨le,cap,small⟩ := fee _ mem b f back.base back.used ceiling
  obtain ⟨_,_,hi,up⟩ := DirectPick.returned_layout call.adapter.start
  have old : Kept H s.mem z.mem := res.prior.seq call.high
    ((Nat.le_add_right H 14).trans back.high)
  have ptr := call.chain.pick.result
  let R := (DirectPick.bases (D.site b f raw) (D.out raw).length n).answer
  have fromSite : (D.site b f raw).free ≤ R := by
    unfold R DirectPick.bases;dsimp only;omega
  have lower : H+14 ≤ R := back.high.trans (call.chain.later.trans fromSite)
  have row : Edge.RowAt z.mem R (D.answer raw) := by
    have physical := call.physical.2.2.2.2.1
    rw [ptr.winner,Int.toNat_natCast,back.read] at physical
    exact physical
  have clean := ptr.clean
  rw [ptr.next,Int.toNat_natCast] at clean
  rw [← res.pc] at le
  exact ⟨z,DirectPick.local_mono call.paid le,by rw [call.pc,res.pc],call.paid.live,old,
    R,_,ptr.winner,ptr.next,lower,hi.trans (up.trans fromSite),rfl,cap,row,
    (fun i => (answer_fits D b f raw i).trans small),clean⟩

#print axioms issued_eq
#print axioms solved_eq
#print axioms answer_fits
#print axioms table
#print axioms winner
end CVPRelease.ListSpine
