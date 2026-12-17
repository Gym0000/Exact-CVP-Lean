import ExactCVP.ReleaseChartPackMove

/-! # Recover the small register frame of the actual normalization code -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open LinftySVP.Algorithm (Instr)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

def scratch := rg 20 21 ∪ ({256} : Finset ℕ)

theorem mem_scratch {i : ℕ} : i ∈ scratch ↔ (20 ≤ i ∧ i ≤ 40) ∨ i = 256 := by
  rw [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

def direct : Instr → Bool
  | .const i _ | .add i _ _ | .sub i _ _ | .mul i _ _ | .ediv i _ _
  | .emod i _ _ | .load i _ => decide ((20 ≤ i ∧ i ≤ 40) ∨ i = 256)
  | .jmpPos .. => true
  | _ => false

theorem direct_hit {op : Instr} {i : ℕ} (ok : direct op = true)
    (hit : writeTarget s op = some i) : i ∈ scratch := by
  rw [mem_scratch]
  cases op <;> simp_all [direct,writeTarget]

variable {t : Text} {b b' : ℕ} {E F : Finset ℕ} {post aux : Memory → Prop}

/-- Every prefix sees only the real register destinations. This applies to
loads as well, but the two indirect stores require separate proofs. -/
theorem direct_runs (path : Runs W t s b E post)
    (ok : ∀ pc, (fragment ctl (lowered t) pc).all direct = true) :
    Runs W t s b scratch post := by
  obtain ⟨v,k,p,hk,out,f,pre⟩ := path
  have w : PrefixIn t s k scratch := by
    intro P z mem live site j hj y hy _ op fetch i hit
    obtain ⟨cmd,member,found⟩ := MatVec.fetch_local (ExactRun.mk p f pre) mem live site j hj y hy
    obtain rfl := Option.some.inj (found.symm.trans fetch)
    exact direct_hit (List.all_eq_true.mp (ok _) _ member) hit
  exact ⟨v,k,p,hk,out,(RSA.RAM.Lib.Scalar.Trace.mk p w).frame,w⟩

/-- A second derivation for the same returning text supplies the smaller
write set. Uniqueness identifies the exact tick, including branch costs. -/
theorem reframe (path : Runs W t s b E post) (proof : Runs W t s b' F aux) :
    Runs W t s b F post := by
  obtain ⟨v,k,p,hk,out,_⟩ := path
  obtain ⟨_,j,q,_,_,_,pre⟩ := proof
  obtain rfl := Attempt.steps_unique p q
  exact ⟨v,k,p,hk,out,(RSA.RAM.Lib.Scalar.Trace.mk p pre).frame,pre⟩

def readOps : Ops :=
  [.const r[22] 0, .add r[20] r[212] r[22], .add r[21] r[213] r[22]]
def saveOps : Ops :=
  [.const r[22] 0, .add r[204] r[20] r[22], .add r[205] r[21] r[22]]
def canonical : Text := .seq (block readOps) (.seq CenterRAM.normalize (block saveOps))
def canonicalWrites := scratch ∪ ({22,204,205} : Finset ℕ)
def normTicks (B : ℕ) := 3+((22+12*B)+3)

structure Canonical (a : Plan d r c) (s : Memory) : Prop where
  num : s 204 = a.Q.num
  den : s 205 = (a.Q.den : ℤ)
  small : ScalarBounds.ratBits a.Q ≤ a.rawBits

theorem norm_run (a : Plan d r c) (C : Cache (15*d+r))
    (x : s 212 = a.num) (y : s 213 = a.den) :
    Runs (a.window C) canonical s (normTicks a.rawBits) canonicalWrites (Canonical a) := by
  have room := (a.layout C).room
  have wide : a.rawBits ≤ ((a.window C).env 0).width :=
    le_trans (by unfold Plan.H; omega) (a.wide C)
  obtain ⟨nx,ny,one⟩ := a.raw
  have first : Runs (a.window C) (block readOps) s 3 scratch
      (fun m => m 20 = a.num ∧ m 21 = a.den) := by
    refine Runs.block readOps ?_ ?_ ⟨?_,?_⟩
    · simp [readOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
        Finsupp.update_apply,x,y]
      omega
    · simp [readOps,writesIn,Named.Op.lower,writeAddress,mem_scratch]
    all_goals simp [readOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,x,y]
  apply (first.mono (F:=canonicalWrites) Finset.subset_union_left le_rfl
    (fun _ _ h => h)).seq_same
  rintro v _ ⟨vx,vy⟩
  have core : Runs (a.window C) CenterRAM.normalize v (22+12*a.rawBits) temps
      (fun m => m 20 = a.Q.num ∧ m 21 = (a.Q.den : ℤ) ∧
        bits (m 20) ≤ a.rawBits ∧ bits (m 21) ≤ a.rawBits) := by
    obtain ⟨u,k,p,hk,n,d,bn,bd⟩ := RSA.RAM.Lib.Scalar.normCore_run
      a.num a.den a.rawBits vx vy room nx ny one wide
    rw [CenterRAM.normalize_eq]
    exact ⟨u,k,p.steps,hk,⟨n,d,bn,bd⟩,p.frame,p.prefixIn⟩
  apply (direct_runs core (fun _ => rfl)).seq
  rintro m _ ⟨num,den,bn,bd⟩
  refine Runs.block saveOps ?_ ?_ ⟨?_,?_,?_⟩
  · simp [saveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply]
    omega
  · simp [saveOps,writesIn,Named.Op.lower,writeAddress]
  · simp [saveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,num]
  · simp [saveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,den]
  · rw [num] at bn
    rw [den] at bd
    exact ScalarBounds.ratBits_le.mpr ⟨bn,bd⟩

#print axioms canonical
#print axioms norm_run
#print axioms reframe

end CVPRelease.ChartPack
