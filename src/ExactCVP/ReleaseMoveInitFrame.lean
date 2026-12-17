import ExactCVP.ReleaseMoveInitPlaced

/-!
# Preserving the caller's register bank through the kernel

The generic Bézout interface allows a larger set of temporaries than its
implementation needs. Inspect the selector's actual direct destinations,
then use the matrix loop's own effective-address proof for indirect stores.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State Instr bits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {W : Window} {m u v : Memory} {t : Text} {j k : ℕ} {E F : Finset ℕ}

/-- Obtain the final frame from a restriction on *all* actual writes. -/
private theorem reframe (step : Steps W t m u k) (pre : PrefixIn t m k E) :
    ExactRun W t m u k E := by
  let s : State := ⟨0,m,false,0,0⟩
  let P := fragment ctl (lowered t) 0
  have site : At P s.pc (fragment ctl (lowered t) s.pc) := At.self _
  obtain ⟨z,mem,_,_,span⟩ := step s rfl
  have ret := (span P rfl site _ le_rfl).run
  have fr := (pre P s rfl rfl site).frame k le_rfl z (by rw [ret]; simp)
  rw [mem] at fr
  exact ⟨step,fr,pre⟩

/-- A placement-polymorphic returning path cannot reach its end earlier.
Use this to combine an independently proved frame with a functional proof. -/
theorem same_ticks (f : ExactRun W t m u k E) (g : ExactRun W t m v j F) : k = j := by
  let s : State := ⟨0,m,false,0,0⟩
  let P := fragment ctl (lowered t) 0
  have site : At P s.pc (fragment ctl (lowered t) s.pc) := At.self _
  obtain ⟨a,_,apc,_,fa⟩ := f.steps s rfl
  obtain ⟨b,_,bpc,_,gb⟩ := g.steps s rfl
  have ha : a ∈ (run P k s).support := by rw [(fa P rfl site _ le_rfl).run]; simp
  have hb : b ∈ (run P j s).support := by rw [(gb P rfl site _ le_rfl).run]; simp
  rcases lt_trichotomy k j with lt | eq | lt
  · exact False.elim ((KernelRAM.before_return g rfl site lt ha).ne apc)
  · exact eq
  · exact False.elim ((KernelRAM.before_return f rfl site lt hb).ne bpc)

theorem refine_writes {post : Memory → Prop} (h : Runs W t m k E post)
    (cert : ∃ v j, ExactRun W t m v j F) : Runs W t m k F post := by
  obtain ⟨u,i,step,rate,out,frame,pre⟩ := h
  obtain ⟨v,j,g⟩ := cert
  have same := same_ticks (show ExactRun W t m u i E from ⟨step,frame,pre⟩) g
  have narrow : PrefixIn t m i F := same.symm ▸ g.writes
  exact ⟨u,i,step,rate,out,(reframe step narrow).frame,narrow⟩

/-- A narrower static write set for the unchanged plan, including all
residue and matrix stores. -/
def planWrites (res dst n : ℕ) : Finset ℕ :=
  rg 20 34 ∪ rg 200 6 ∪ rg 213 3 ∪ rg 220 5 ∪ {227,256} ∪ rg res n ∪ rg dst (n*n)

variable {p res dst n H M : ℕ}

theorem mem_planWrites {a : ℕ} : a ∈ planWrites res dst n ↔
    20 ≤ a ∧ a < 54 ∨ 200 ≤ a ∧ a < 206 ∨ 213 ≤ a ∧ a < 216 ∨ 220 ≤ a ∧ a < 225 ∨
    a = 227 ∨ a = 256 ∨ res ≤ a ∧ a < res+n ∨ dst ≤ a ∧ a < dst+n*n := by
  simp only [planWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

/-- Stores must be verified dynamically, so this test refuses every store. -/
private def localDest : Instr → Bool
  | .store .. => false
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
  | .load d _ | .randBit d => decide (20 ≤ d ∧ d < 54 ∨ d = 227 ∨ d = 256)
  | .jmpPos .. | .halt => true

private theorem select_local (pc : ℕ) :
    (fragment ctl (lowered KernelRAM.select) pc).all localDest = true := rfl

private theorem select_frame (f : ExactRun W KernelRAM.select m u k KernelRAM.scratch) :
    ExactRun W KernelRAM.select m u k (planWrites res dst n) := by
  apply reframe f.steps
  intro P s hm live site j hj y hy _ i fetch a hit
  obtain ⟨op,mem,eq⟩ := MatVec.fetch_local f hm live site j hj y hy
  obtain rfl := Option.some.inj (eq.symm.trans fetch)
  have ok := List.all_eq_true.mp (select_local s.pc) _ mem
  rw [mem_planWrites]
  cases op <;> simp [localDest,writeTarget] at ok hit <;> omega

private theorem kernel_frame {z : GDD.External.GFH.Residues n M} [NeZero M]
    (l : KernelRAM.Layout W res dst n) (e : KernelRAM.Input res dst z m)
    (wide : KernelRAM.width M.size ≤ W.width) :
    ∃ v j, ExactRun W KernelRAM.code m v j (planWrites res dst n) := by
  obtain ⟨u,_,f,_,test⟩ := KernelRAM.select_exact l e wide
  have a := select_frame (res := res) (dst := dst) (n := n) f
  have flag : 227 ∈ planWrites res dst n := mem_planWrites.mpr (by omega)
  have ctrl : ctl ∈ planWrites res dst n := mem_planWrites.mpr (by rw [show ctl = 256 from rfl]; omega)
  have room := l.room
  by_cases on : 0 < u 46
  · have small := test.small
    rw [test.ready.coef] at small
    obtain ⟨v,k,step,_,_,frame,pre⟩ :=
      KernelRAM.fill_run l test.ready (KernelRAM.choice_bounds z).1 small wide
    have fill : ExactRun W KernelRAM.fill u v k (KernelRAM.loopWrites dst n) :=
      ⟨step,frame,pre⟩
    have sub : KernelRAM.loopWrites dst n ⊆ planWrites res dst n := by
      intro i hi
      rw [KernelRAM.loopWrites,Finset.mem_union,KernelRAM.mem_work,mem_rg] at hi
      rw [mem_planWrites]
      omega
    have done := KernelRAM.constant (s := v) 227 1 room flag (address_word (i := 1) (by omega))
    exact ⟨_,_,a.seq (KernelRAM.branch_on (r := 46) (b := KernelRAM.reject)
      room on (test.wide l) ((fill.enlarge sub).seq done))⟩
  · have reset := KernelRAM.constant (s := u) 227 0 room flag (Nat.zero_le _)
    exact ⟨_,_,a.seq (KernelRAM.branch_off (r := 46) (a := KernelRAM.accept)
      room on (test.wide l) ctrl reset)⟩

open NetFront (resPtr modulus residueBlock)

variable {x : NetTape.Tape n H}

private theorem active_frame (l : MovePlan.Layout W p res dst n H)
    (start : NetFront.Result p x m) (out : m 225 = (res : ℤ)) (mat : m 226 = (dst : ℤ))
    (on : m 220 = 1) :
    ∃ v j, ExactRun W MovePlan.active m v j (planWrites res dst n) := by
  have good := start.good (start.active_iff.mp on)
  have pos := (start.active_values on).2.2.1
  have size := (start.ranges on).2.2.2.2.1
  rw [good.modulus, Int.toNat_natCast] at pos size
  let : NeZero (modulus x) := ⟨pos.ne'⟩
  have raw : ResidueRAM.Entry m (modulus x) (resPtr p H) res (residueBlock x) :=
    ⟨start.rank,start.height,good.modulus,start.residue,out,Draw.tagged_ofFn_iff.mpr start.resident⟩
  obtain ⟨u,f,digits⟩ := ResidueRAM.residue_path pos (Nat.size_le.mp size) l.digits raw
  have saved := f.frame 226 (by have := l.kernel.srcHigh; rw [ResidueRAM.mem_writes]; omega)
  let z := Residue.paddedDraw n (modulus x) H 1 (residueBlock x)
  have entry : KernelRAM.Input res dst z u :=
    ⟨digits.count,digits.modulus,digits.target,saved.trans mat,digits.cells⟩
  have wide : KernelRAM.width (modulus x).size ≤ W.width := by
    have := l.room
    unfold MovePlan.width at this
    unfold KernelRAM.width
    omega
  obtain ⟨v,j,g⟩ := kernel_frame l.kernel entry wide
  have sub : ResidueRAM.writes res n ⊆ planWrites res dst n := by
    intro i hi
    rw [ResidueRAM.mem_writes] at hi
    rw [mem_planWrites]
    omega
  have d := Lookup.widenPath f sub
  exact ⟨v,_,(Edge.ExactRun.mk d.steps d.frame d.prefixIn).seq g⟩

/-- The real dispatch preserves 100 through 199 on both branches, including
the signed Euclidean calculation on an active draw. -/
theorem plan_runs {d : ℕ} (A : Spec.Basis d n) (l : MovePlan.Layout W p res dst n H)
    (e : MovePlan.Entry m p res dst x) :
    Runs W MovePlan.text m (MovePlan.ticks n H) (planWrites res dst n)
      (fun v => MovePlan.Output A dst v (NetTape.prepare A H x)) := by
  apply refine_writes (MovePlan.runs l e A)
  obtain ⟨u,f,start⟩ := NetFront.front_path l.front e.toEntry
  have sub : NetFront.writes ⊆ planWrites res dst n := by
    intro i hi
    rw [NetFront.mem_writes] at hi
    rw [mem_planWrites]
    omega
  have g := Lookup.widenPath f sub
  have first := Edge.ExactRun.mk g.steps g.frame g.prefixIn
  have room := l.kernel.room
  by_cases valid : NetFront.u x ≤ H ∧ NetFront.v x ≤ H
  · have on := start.active_iff.mpr valid
    have wide : bits (u 220) ≤ (W.env 0).width := by
      rw [on]
      exact address_word (i := 1) (by omega)
    obtain ⟨_,_,last⟩ := active_frame l start ((f.frame 225 (by decide)).trans e.out)
      ((f.frame 226 (by decide)).trans e.mat) on
    exact ⟨_,_,first.seq (KernelRAM.branch_on (r := ⟨220,by decide⟩) (b := KernelRAM.reject)
      room (show 0 < u 220 by omega) wide last)⟩
  · have off := start.padding_iff.mpr (by omega)
    have wide : bits (u 220) ≤ (W.env 0).width := by rw [off]; exact Nat.zero_le _
    have flag : 227 ∈ planWrites res dst n := mem_planWrites.mpr (by omega)
    have ctrl : ctl ∈ planWrites res dst n := mem_planWrites.mpr (by rw [show ctl = 256 from rfl]; omega)
    have reset := KernelRAM.constant (s := u) 227 0 room flag (Nat.zero_le _)
    exact ⟨_,_,first.seq (KernelRAM.branch_off (r := ⟨220,by decide⟩) (a := MovePlan.active)
      room (show ¬0 < u 220 by omega) wide ctrl reset)⟩

#print axioms same_ticks
#print axioms refine_writes
#print axioms plan_runs
end CVPRelease.MoveInit
