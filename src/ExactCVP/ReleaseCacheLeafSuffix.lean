import ExactCVP.ReleaseCacheLeafTrace

/-! # Transport through a projected suffix and a further positive rescaling -/

namespace CVPRelease.CacheLeaf

open CVPBase RationalChart CVP.BinaryFiber
open Spec (Basis)
open GramRebase (Represents cache scale projected)
open GramCore (Data Column)
open LinftySVP.Algorithm (State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

variable {m n l N d r c k : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
    {A : Basis m n} {t : Fin m → ℚ}

/-- Common factors need not be removed between two calls. -/
theorem rescale (rep : Represents X y D A t) {f : ℤ} (pos : 0 < f) :
    Represents (fun j i => f * X j i) (fun i => f * y i) (f * D) A t := by
  refine ⟨mul_pos pos rep.pos, fun j => ?_, ?_⟩
  · funext i
    rw [GramCore.basis_col, ← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Int.cast_mul, Int.cast_mul, rep.entry, mul_assoc]
  · funext i
    have h := congrFun rep.vector i
    rw [← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul,
      h, mul_assoc]

/-- The sole reindexing records the shape chosen by the leaf. -/
def suffixData (X : Data m n) (y : Column m) (e : n-l = N) : Data m N :=
  fun j i => projected X y l i (Fin.cast e.symm j)

def suffixBasis (A : Basis m n) (e : n-l = N) : Basis m N :=
  fun i j => Projector.image A l i (Fin.cast e.symm j)

/-- Reuse the projected integer columns and target from the Gram run.
The new denominator is the product of its pivot scale and the old scale.
This includes both endpoints and can be iterated. -/
theorem suffix (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (cut : l ≤ n) (e : n-l = N) :
    Represents (suffixData X y e) (GramCore.run X y l).target (scale X y D l)
      (suffixBasis A e) (projectOff A l t) ∧ LinearIndependent ℚ (suffixBasis A e).col := by
  obtain ⟨positive, cols, rhs⟩ := rep.at_cut full cut
  refine ⟨⟨positive, fun j => ?_, rhs⟩, ?_⟩
  · funext i
    rw [GramCore.basis_col, ← GramInteger.cast_apply]
    exact cols i (Fin.cast e.symm j)
  · subst N
    exact Projector.image_independent A full l

def suffixCache (X : Data m n) (y : Column m) (D : ℤ) (e : n-l = N) :=
  cache (scale X y D l) (suffixData X y e) (GramCore.run X y l).target

/-- Any cut of any projected suffix with the indicated request shape.
Both full rank and the denominator for this request are derived here. -/
theorem suffix_producer {q : Request d r m c} {P : Program} {z : State}
    {a : LeafPorts.Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (cut : l ≤ n) (e : n-l = 15*d+r)
    (basis : q.A = suffixBasis A e) (target : q.t = projectOff A l t)
    (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (b : Layout q a s v) (h : Input (suffixCache X y D e) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (image z.pc)) :
    let C := suffixCache X y D e
    ∃ w j u μ, Execution C q a k s v P z w j ∧
      Production q a k P z w u j (ticks C q) (fee C q s v z.pc) (writes q a s) μ ∧
      ∀ x ∈ μ.support, x.state.pc = z.pc+843 ∧
        Accounting q a k P z w j (fee C q s v z.pc) (writes q a s) x := by
  obtain ⟨p, ind⟩ := suffix rep full cut e
  rw [← basis, ← target] at p
  rw [← basis] at ind
  obtain ⟨w, j, u, μ, call, _, _, _, prod, pc⟩ := producer p ind hq hn b h live code
  exact ⟨w, j, u, μ, call, prod, fun x hx =>
    ⟨pc x hx, (prod.exits x hx).accounting call.paid b.ports call.ready.ports⟩⟩

#print axioms suffixData
#print axioms suffixCache
#print axioms rescale
#print axioms suffix
#print axioms suffix_producer

end CVPRelease.CacheLeaf
