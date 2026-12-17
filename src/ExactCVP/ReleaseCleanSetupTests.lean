import ExactCVP.ReleaseCleanSetupBoundary

/-! # Physical examples with signed data, repeated rows and a gap before F -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

namespace Test

open Represent.Test (basis target X V rows expected scale)
variable {s : CPU} {P : Prog}

/-- Test fixture writing exactly the twelve requested register cells. -/
noncomputable def load (D : Descriptor) (u m n : ℕ) (v : Mem) : Mem :=
  let x := (((v.update 120 m).update 121 n).update 122 D.matrix).update 123 D.target
  let y := ((x.update 102 D.source).update 107 u).update 130 D.a
  let z := ((y.update 131 D.d).update 132 D.e).update 133 D.b
  (z.update 134 D.q).update 135 D.free

theorem args (D : Descriptor) (u m n : ℕ) (v : Mem) : Args D u m n (load D u m n v) := by
  constructor <;> simp [load, Finsupp.update_apply]

theorem high (D : Descriptor) (u m n : ℕ) (v : Mem) (i : ℕ) (hi : 135 < i) :
    load D u m n v i = v i := by
  have ne (r : ℕ) (h : r ≤ 135) : i ≠ r := by omega
  simp [load, Finsupp.update_apply, ne]

def cfg (a d : ℕ) (b : ℤ) : Descriptor := ⟨258,260,261,400,a,d,6,b,8⟩

noncomputable def data (v : Mem) : Mem :=
  let x := ((v.update 258 (-3)).update 259 6).update 260 (-3)
  let y := (((x.update 261 5).update 262 0).update 263 (-2)).update 264 0
  let z := (((y.update 265 (-1)).update 266 0).update 267 4).update 268 0
  let c := (((z.update 269 1).update 270 (-1)).update 271 3).update 272 0
  (((c.update 273 1).update 274 (-1)).update 275 (-2)).update 276 0

noncomputable def entry (v : Mem) (a d : ℕ) (b : ℤ) := load (cfg a d b) 8 1 2 (data v)

theorem input (v : Mem) (a d : ℕ) (b : ℤ) : Input (cfg a d b) X V rows (entry v a d b) := by
  refine ⟨args _ 8 1 2 _, ?_, ?_, ?_⟩
  · intro i j
    rw [entry, high _ _ _ _ _ _ (by simp [cfg]; omega)]
    fin_cases i
    fin_cases j <;> norm_num [cfg, data, X, Finsupp.update_apply]
  · intro i
    rw [entry, high _ _ _ _ _ _ (by simp [cfg])]
    fin_cases i
    norm_num [cfg, data, V, Finsupp.update_apply]
  · intro i j
    rw [entry, high _ _ _ _ _ _ (by simp [cfg]; omega)]
    change Fin 8 at i
    fin_cases i <;> fin_cases j <;> norm_num [cfg, data, Finsupp.update_apply] <;> rfl

theorem untouched (v : Mem) (a d : ℕ) (b : ℤ) (i : ℕ) (hi : 277 ≤ i) :
    entry v a d b i = v i := by
  rw [entry, high _ _ _ _ _ _ (by omega)]
  have ne (r : ℕ) (h : r ≤ 276) : i ≠ r := by omega
  simp [data, Finsupp.update_apply, ne]

theorem all (v : Mem) (a d : ℕ) (b : ℤ) (mem : s.mem = entry v a d b)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (cfg a d b) basis target X V rows P s z k ∧
      z.mem 218 = 468 ∧ z.mem 248 = 484 ∧
      ∀ j ≤ k, ∀ y ∈ (execute P j s).support, y.mem 399 = v 399 ∧ y.mem 484 = v 484 := by
  have hi : High (cfg a d b) rows.length 1 2 := by constructor <;> simp only [cfg] <;> decide
  obtain ⟨z, k, p⟩ := placed hi (by rw [mem]; exact input v a d b) scale
    (by change (0 : ℤ) < 8; decide) live code le_rfl
  refine ⟨z, k, p, p.out.address, p.out.next, ?_⟩
  intro j hj y hy
  rw [p.outside hj hy 399 (by decide) (.inl (by change 399 < 400; decide)),
    p.outside hj hy 484 (by decide) (.inr (by exact Nat.le_refl 484)), mem,
    untouched _ _ _ _ _ (by decide), untouched _ _ _ _ _ (by decide)]
  exact ⟨rfl,rfl⟩

theorem equal_cap (v : Mem) (mem : s.mem = entry v 1 0 0)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (cfg 1 0 0) basis target X V rows P s z k ∧
      z.mem 46 = 0 ∧ z.mem 41 = 2 ∧ WordsAt z.mem 468 [-1,0,1,-1] ∧ z.mem 472 = v 472 := by
  obtain ⟨z, k, p, _⟩ := all v 1 0 0 mem live code
  have eq : (rawRows (cfg 1 0 0) basis target rows).length = 2^exponent (cfg 1 0 0) :=
    (CleanJoint.Test.raw 1 0 0).trans (by decide)
  have ys : answer (cfg 1 0 0) basis target rows = [![-1,0], ![1,-1]] :=
    (CleanJoint.Test.checked 1 0 0).trans rfl
  have words := p.out.words
  have count := p.out.count
  rw [ys] at words count
  have tail : z.mem 472 = s.mem 472 := p.tail le_rfl (by rw [p.phase.path.path]; simp) 4
    (by rw [ys]; decide) (by decide)
  rw [mem, untouched _ _ _ _ _ (by decide)] at tail
  exact ⟨z, k, p, (p.equal_cap eq).1, count, words, tail⟩

theorem overflow (v : Mem) (mem : s.mem = entry v 1 0 10)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (cfg 1 0 10) basis target X V rows P s z k ∧
      z.mem 46 = 1 ∧ z.mem 41 = 0 ∧ TrimRAM.readRows 2 z.mem = [] ∧ z.mem 248 = 484 ∧
      ∀ j ≤ k, ∀ y ∈ (execute P j s).support, ∀ i < 16, y.mem (468+i) = v (468+i) := by
  obtain ⟨z, k, p, _, next, _⟩ := all v 1 0 10 mem live code
  have len : (rawRows (cfg 1 0 10) basis target rows).length = 3 :=
    (CleanJoint.Test.raw 1 0 10).trans (by decide)
  obtain ⟨_, count, _, empty, frame⟩ := p.overflow (by rw [len]; decide)
  obtain ⟨pow, diff, _⟩ := p.measure
  have two : z.mem 22 = 2 := pow
  rw [len] at diff
  refine ⟨z, k, p, by omega, count, empty, next, ?_⟩
  intro j hj y hy i hi
  exact (frame j hj y hy i hi).trans (by rw [mem]; exact untouched _ _ _ _ (468+i) (by omega))

/-- The third score is exactly on the fractional margin. The public
exponent is enormous, whereas the power actually built here is sixteen. -/
theorem threshold (v : Mem) (mem : s.mem = entry v (2^80) 1 10)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (cfg (2^80) 1 10) basis target X V rows P s z k ∧
      z.mem 22 = 16 ∧ z.mem 41 = 3 ∧ TrimRAM.readRows 2 z.mem = expected ∧
      WordsAt z.mem 468 [-1,0,1,-1,-2,0] ∧ k ≤ 4000 := by
  obtain ⟨z, k, p, _⟩ := all v (2^80) 1 10 mem live code
  have eq : answer (cfg (2^80) 1 10) basis target rows = expected := by
    rw [← limited_answer (X := X) (V := V) scale]
    exact (CleanJoint.Test.checked 4 0 10).trans rfl
  have count := p.out.count
  have words := p.out.words
  rw [eq] at count words
  exact ⟨z, k, p, p.measure.1.trans (by decide), count, p.out.rows.trans eq, words,
    p.phase.path.bound.trans (by decide)⟩

#print axioms equal_cap
#print axioms overflow
#print axioms threshold

end Test

end CVPRelease.CleanSetup
