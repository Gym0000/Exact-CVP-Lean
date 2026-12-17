import ExactCVP.ReleaseCleanSetupBlocks

/-! # Paid construction of the complete CleanJoint descriptor -/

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

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem setup_away {i : ℕ} (h : 256 < i ∨ (100 ≤ i ∧ i ≤ 135)) : i ∉ setupRegs := by
  simp only [setupRegs, loadRegs, scalarRegs, indexRegs, tailRegs, Setup.loopWrites,
    Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Args.keep {E : Finset ℕ} (a : Args D u m n v) (fr : SameOutside E v y)
    (sub : E ⊆ setupRegs) : Args D u m n y := by
  have eq (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 135) :=
    fr i fun mem => setup_away (.inr ⟨lo, hi⟩) (sub mem)
  constructor <;> rw [eq _ (by decide) (by decide)] <;>
    first | exact a.rows | exact a.cols | exact a.matrix | exact a.target | exact a.source
          | exact a.count | exact a.a | exact a.d | exact a.e | exact a.b | exact a.q | exact a.free

structure Installed (D : Descriptor) (u m n : ℕ) (v : Mem) : Prop where
  table : ScoreRAM.TableArgs D.matrix D.target D.source (bases D u n).work.scores m n u v
  extra : Represent.Extra (bases D u n) v
  saved : CleanJoint.Saved (params D u n) (dst D u n) v
  next : v 248 = (nextFree D u n : ℤ)

theorem install (l : Layout W D u m n) (a : Args D u m n v)
    (wide : CleanJoint.width (params D u n) w m n ≤ W.width) :
    Runs W setup v (setupTicks n) setupRegs (Installed D u m n) := by
  have room := l.original.score.room
  have large : 2 ≤ (W.env 0).width := by simp [Window.env]
  have power : n+1 ≤ (W.env 0).width := by
    rw [← Nat.size_pow]
    exact address_word l.original.parity.win.last.count
  apply (load_run l a).seq
  rintro v₁ f₁ ⟨args, count, dim⟩
  have a₁ := a.keep f₁ Finset.subset_union_left
  apply (Setup.pow_run room large power dim).seq
  intro v₂ f₂ pow
  have a₂ := a₁.keep f₂ (Finset.subset_union_left.trans Finset.subset_union_right)
  apply (scalar_run l a₂ wide).seq
  intro v₃ f₃ saved
  have a₃ := a₂.keep f₃ (Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right))
  apply (index_run l a₃ ((f₃ 21 (by decide)).trans pow)).seq
  rintro v₄ f₄ ⟨score, extra⟩
  have a₄ := a₃.keep f₄ (Finset.subset_union_left.trans (Finset.subset_union_right.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)))
  apply (tail_run l a₄ extra.dest).result
  rintro v₅ f₅ ⟨sc, ids, dest, next⟩
  have old := f₂.union_trans (f₃.union_trans (f₄.union_trans f₅))
  have rest := f₄.union_trans f₅
  refine ⟨⟨⟨(old 210 (by decide)).trans args.rows, (old 211 (by decide)).trans args.cols,
    (old 212 (by decide)).trans args.matrix, (old 213 (by decide)).trans args.target,
    (old 214 (by decide)).trans args.coeff⟩, (old 215 (by decide)).trans count,
    (f₅ 216 (by decide)).trans score⟩,
    ⟨(f₅ 230 (by decide)).trans extra.keys, (f₅ 231 (by decide)).trans extra.last,
     (f₅ 232 (by decide)).trans extra.winner, (f₅ 233 (by decide)).trans extra.best,
     (f₅ 234 (by decide)).trans extra.out, (f₅ 235 (by decide)).trans extra.dest⟩,
    ⟨(rest 240 (by decide)).trans saved.a, (rest 241 (by decide)).trans saved.d,
     (rest 242 (by decide)).trans saved.e, (rest 243 (by decide)).trans saved.b,
     (rest 244 (by decide)).trans saved.q, sc, ids, dest⟩, next⟩

abbrev Ready (D : Descriptor) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (v : Mem) :=
  CleanJoint.Input (bases D xs.length n) (params D xs.length n) (dst D xs.length n) X V xs v

theorem setup_run (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (input : Input D X V xs v)
    (wide : CleanJoint.width (params D xs.length n) w m n ≤ W.width) :
    Runs W setup v (setupTicks n) setupRegs (fun y =>
      Ready D X V xs y ∧ y 248 = (nextFree D xs.length n : ℤ)) := by
  apply (install (h.layout bound) input.args wide).result
  intro y fr out
  have hx := h.xHigh
  have hv := h.vHigh
  have hs := h.sHigh
  refine ⟨⟨⟨⟨out.table, ?_, ?_, ?_⟩, out.extra⟩, out.saved⟩, out.next⟩
  · intro i j
    exact (fr _ (setup_away (.inl (by simp only [bases]; omega)))).trans (input.matrix i j)
  · intro i
    exact (fr _ (setup_away (.inl (by simp only [bases]; omega)))).trans (input.target i)
  · intro i j
    exact (fr _ (setup_away (.inl (by simp only [bases]; omega)))).trans (input.source i j)

/-- Width measured from the resident arrays before touching any register. -/
noncomputable def dataWidth (D : Descriptor) (u m n : ℕ) (v : Mem) :=
  Represent.dataWidth v (bases D u n) u m n

theorem Input.fits (h : Input D X V xs v) : Represent.Fits (dataWidth D xs.length m n v) X V xs := by
  have le {i : ℕ} (mem : i ∈ Represent.sources (bases D xs.length n) xs.length m n) :
      bitCount (v i) ≤ dataWidth D xs.length m n v :=
    Finset.le_sup (f := fun j => bitCount (v j)) mem
  constructor
  · intro i j
    rw [← h.matrix i j]
    exact le (Finset.mem_union_left _ (Finset.mem_union_left _ (Edge.row_mem D.matrix i j)))
  · intro i
    rw [← h.target i]
    exact le (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by
      simp only [bases]; omega))))
  · intro i j
    rw [← h.source i j]
    exact le (Finset.mem_union_right _ (Edge.row_mem D.source i j))

#print axioms install
#print axioms setup_run
#print axioms Input.fits

end CVPRelease.CleanSetup
