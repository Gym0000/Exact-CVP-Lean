import ExactCVP.Base
import ExactCVP.DrawLaw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- Row-major flattening is bijective, including empty matrices. -/
def drawRows (k n : ℕ) : (Fin k → Fin n → Bool) ≃ (Fin (k*n) → Bool) :=
  (Equiv.curry (Fin k) (Fin n) Bool).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

theorem drawRows_cell {k n : ℕ} (a : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n) :
    drawRows k n a (finProdFinEquiv (i, j)) = a i j := by
  change Function.uncurry a (finProdFinEquiv.symm (finProdFinEquiv (i, j))) = a i j
  rw [Equiv.symm_apply_apply]
  rfl

theorem drawRows_flat {k n : ℕ} (a : Fin k → Fin n → Bool) :
    List.ofFn (drawRows k n a) = flat a := by
  rw [List.ofFn_mul, flat]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [← drawRows_cell a i j]
  apply congrArg (drawRows k n a)
  apply Fin.ext
  change i.val*n+j.val = j.val+n*i.val
  ac_rfl

/-- A tape consists of the offset followed by the row-major matrix. -/
def drawParamEquiv (k n : ℕ) :
    (Fin k → Bool) × (Fin k → Fin n → Bool) ≃ (Fin (k+k*n) → Bool) :=
  (Equiv.prodCongr (Equiv.refl _) (drawRows k n)).trans (Fin.appendEquiv k (k*n))

theorem drawParam_list {k n : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool) :
    List.ofFn (drawParamEquiv k n (e, a)) = List.ofFn e ++ flat a := by
  change List.ofFn (Fin.append e (drawRows k n a)) = _
  rw [List.ofFn_fin_append, drawRows_flat]

theorem drawUniform_params (k n : ℕ) {D : Type} (f : (Fin (k+k*n) → Bool) → D) :
    (drawUniform (Fin (k+k*n) → Bool)).map f =
    (drawUniform (Fin k → Bool)).bind fun e =>
      (drawUniform (Fin k → Fin n → Bool)).map fun a => f (drawParamEquiv k n (e, a)) :=
  drawUniform_split (drawParamEquiv k n) f

theorem drawTagged_ofFn {m : Memory} {ep L : ℕ} {t : Fin L → Bool} :
    Tagged m ep (List.ofFn t) ↔ ∀ i, m (ep+i.val) = tag (t i) := by
  constructor
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simp⟩
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simpa using i.isLt⟩

/-- Readback as an observation of memory, without modifying the program. -/
def drawRead (ep L : ℕ) (m : Memory) : Fin L → Bool :=
  fun i => decide (m (ep+i.val) = 2)

theorem drawRead_tagged {m : Memory} {ep L : ℕ} {t : Fin L → Bool}
    (h : Tagged m ep (List.ofFn t)) : drawRead ep L m = t := by
  funext i
  rw [drawRead, drawTagged_ofFn.mp h i]
  cases t i <;> decide

def drawReadParams (ep k n : ℕ) (s : State) :
    (Fin k → Bool) × (Fin k → Fin n → Bool) :=
  (drawParamEquiv k n).symm (drawRead ep (k+k*n) s.mem)

theorem drawReadParams_tagged {s : State} {ep k n : ℕ} {e : Fin k → Bool}
    {a : Fin k → Fin n → Bool} (h : Tagged s.mem ep (List.ofFn e ++ flat a)) :
    drawReadParams ep k n s = (e, a) := by
  rw [← drawParam_list] at h
  rw [drawReadParams, drawRead_tagged h, Equiv.symm_apply_apply]

end Pilot.B
