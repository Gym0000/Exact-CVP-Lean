import ExactCVP.ReleaseEmptyTreeFrame

/-! # The zero reservation with protected caller registers

The view relates the two rank registers to the original interface.
It is used only in the proof. The original rank register in the caller bank
is never read or overwritten by the reservation.
-/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

open LinftySVP.Algorithm (addressBits init)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

noncomputable def view (m : Memory) := ((m.update 225 (m 228)).update 248 (m 229)).update 229 0

variable {F n k : ℕ} {m v : Memory}

/-- Renaming commutes with the two successive block evaluations on
every memory, even away from the zero-mark precondition. -/
theorem reserve_eq (m : Memory) :
    view (evalBlock reserveOps m) = evalBlock ZeroMarks.reserveOps (view m) := by
  ext i
  simp [view,evalBlock,reserveOps,ZeroMarks.reserveOps,Named.Op.lower,eval,Finsupp.update_apply]
  split_ifs <;> first | rfl | omega

structure Reserved (F n k : ℕ) (v : Memory) : Prop where
  rows : ZeroMarks.Rows F n k (ZeroMarks.zeros n k) (view v)
  cursor : v 219 = (ZeroMarks.stop F n k : ℤ)
  actual : WordsAt v F (cw (ZeroMarks.zeros n k))
  clean : Clean (ZeroMarks.stop F n k) v

theorem view_high (hi : 256 < F) : view m F = m F := by
  simp [view,Finsupp.update_apply,show F ≠ 248 by omega,show F ≠ 229 by omega,show F ≠ 225 by omega]

/-- Two equal-length library runs of the same text agree even across
different window choices. -/
theorem same {W V : Window} {m u w : Memory} {t : Text} {k : ℕ}
    (l : Steps W t m u k) (r : Steps V t m w k) : u = w := by
  let cpu := init m
  have on : cpu.halted = false := rfl
  let H := image t cpu.pc
  have here : At H cpu.pc (image t cpu.pc) := by
    change At (image t 0) 0 (image t 0)
    exact At.self _
  obtain ⟨x,hx,_,_,one⟩ := l cpu rfl
  obtain ⟨y,hy,_,_,two⟩ := r cpu rfl
  have eq := (one H on here _ le_rfl).run.symm.trans (two H on here _ le_rfl).run
  have xy : x = y := (PMF.mem_support_pure_iff ..).mp (by rw [← eq]; simp)
  subst y
  exact hx.symm.trans hy

theorem reserve_safe (hi : 256 < F) (a : ZeroMarks.Args F n k (view m)) :
    safeBlock (ZeroMarks.window F n k) reserveOps m ∧
    safeBlock (ZeroMarks.window F n k) ZeroMarks.reserveOps (view m) := by
  let w := ZeroMarks.window F n k
  have top : w.hi = F+k*n+n+k := rfl
  have word (i : ℕ) (b : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := address_word b
  have hf := word F (by omega)
  have hn := word n (by omega)
  have hk := word k (by omega)
  have ho : 1 ≤ (w.env 0).width := word 1 (by omega)
  have hw : bits ((k : ℤ)*n) ≤ (w.env 0).width := by
    rw [← Nat.cast_mul]
    exact word (k*n) (by omega)
  have dim := a.rank
  have base := a.base
  have used := a.count
  simp [view,Finsupp.update_apply] at dim base used
  change safeBlock w reserveOps m ∧ safeBlock w ZeroMarks.reserveOps (view m)
  constructor
  · simp [reserveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,dim,base,used]
    omega
  · simp [ZeroMarks.reserveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,a.rank,a.base,a.count]
    omega

/-- The actual six ticks and the specification's six ticks agree under
the rank register renaming. The data and the free cursor agree literally. -/
theorem reserve_simulation {u : Memory} {W : Window}
    (hi : 256 < F) (z : ZeroMarks.Args F n k (view m)) (clean : Clean F m)
    (path : Edge.ExactRun W reserve m u 6 registers) :
    Runs (ZeroMarks.window F n k) ZeroMarks.reserve (view m) 6 ZeroMarks.registers
      (fun w => w = view u ∧ ZeroMarks.Rows F n k (ZeroMarks.zeros n k) w) ∧
    WordsAt u F (cw (ZeroMarks.zeros n k)) ∧ u 219 = (ZeroMarks.stop F n k : ℤ) := by
  obtain ⟨physical,original⟩ := reserve_safe hi z
  have fr : Clean F (view m) := fun i b => (view_high (hi.trans_le b)).trans (clean _ b)
  obtain ⟨u',e,rows,_⟩ := ZeroMarks.reserve_exact hi z fr
  have eq : u' = view u := by
    rw [same path.steps (Steps.block reserveOps physical),reserve_eq]
    exact same e.steps (Steps.block ZeroMarks.reserveOps original)
  subst u'
  refine ⟨e.runs ⟨rfl,rows⟩,fun i =>
    (view_high (by omega : 256 < F+i.val)).symm.trans (rows.data i),?_⟩
  simpa [view,Finsupp.update_apply] using rows.cursor

theorem reserve_exact (hi : 256 < F) (a : ZeroMarks.Args F n k (view m))
    (fresh : Clean F m) :
    ∃ v, Edge.ExactRun (ZeroMarks.window F n k) reserve m v 6 registers ∧ Reserved F n k v := by
  have safe := (reserve_safe hi a).1
  have wr : writesIn registers reserveOps m := by
    simp [registers,reserveOps,writesIn,Named.Op.lower,writeAddress]
  let v := evalBlock reserveOps m
  have path : Edge.ExactRun (ZeroMarks.window F n k) reserve m v 6 registers :=
    Edge.ExactRun.ofBlock reserveOps safe wr
  obtain ⟨run,actual,cursor⟩ := reserve_simulation hi a fresh path
  obtain ⟨_,_,_,_,⟨rfl,rows⟩,_⟩ := run
  refine ⟨v,path,rows,cursor,actual,?_⟩
  intro i b
  have high : 256 < i := by unfold ZeroMarks.stop at b; omega
  exact (view_high high).symm.trans (rows.clean i b)

#print axioms reserve_simulation
#print axioms reserve_eq
#print axioms reserve_exact
end CVPRelease.EmptyTree
