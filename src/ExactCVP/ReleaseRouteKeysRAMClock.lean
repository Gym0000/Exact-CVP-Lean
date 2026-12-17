import ExactCVP.ReleaseRouteEvent
import ExactCVP.ReleaseRootPass

/-!
# Exact clocks for returning fragments

The single-row API gives an upper bound. To compose exact clocks we retain
the step index and count both paths of a conditional separately. In particular
only the nonpositive branch executes the two-instruction transfer.
-/

namespace CVPRelease.RouteKeysRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Slots (Exact)

namespace Clock

variable {w : Window} {s : LinftySVP.Algorithm.Memory} {r : Fin 256} {t b : Text}
    {E : Finset ℕ} {k n : ℕ} {post : LinftySVP.Algorithm.Memory → Prop}

theorem atom (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w s (op.lower bank 0)) (write : (op.lower bank 0).writeAddress s ∈ E)
    (value : post ((op.lower bank 0).eval s false)) :
    Exact w (.atom op) s 1 E post := by
  refine ⟨_, Steps.atom op det safe, value, ?_, prefixIn_atom op write⟩
  intro p hp
  exact (op.lower bank 0).eval_preserves s false p (fun eq => hp (eq ▸ write))

theorem positive (on : 0 < s r.val) (room : ctl < w.hi)
    (wide : LinftySVP.Algorithm.bits (s r.val) ≤ (w.env 0).width) (yes : Exact w t s k E post) :
    Exact w (.ifPos r t b) s (1+k) E post := by
  obtain ⟨v,steps,out,fr,pre⟩ := yes
  have path := (show Build.Trace w E t s v k from ⟨steps,fr,pre⟩).ifPos (b := b) on room wide
  exact ⟨_,path.steps,out,path.frame,path.writes⟩

theorem skipBranch (off : ¬0 < s r.val) (room : ctl < w.hi)
    (wide : LinftySVP.Algorithm.bits (s r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E)
    (done : post (s.update ctl 1)) :
    Exact w (.ifPos r t .skip) s 3 E post := by
  have skip : Build.Trace w E .skip s s 0 :=
    ⟨Steps.skip w s,SameOutside.refl E s,prefixIn_skip s E⟩
  have path := skip.ifNonpos (a := t) off room wide ctrl
  exact ⟨_,path.steps,done,path.frame,path.writes⟩

/-- A countdown where the price of an iteration may depend on its index. -/
theorem countdown {I : ℕ → LinftySVP.Algorithm.Memory → Prop} {cost price : ℕ → ℕ}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (bound : n ≤ w.hi) (init : I n s)
    (counter : ∀ j v, I j v → v r.val = (j : ℤ))
    (stable : ∀ j v, I j v → I j (v.update ctl 1))
    (exit : cost 0 = 3)
    (charge : ∀ j < n, cost (j+1) = 1 + price j + 2 + cost j)
    (step : ∀ j v, j < n → I (j+1) v → Exact w b v (price j) E (I j)) :
    Exact w (.whilePos r b) s (cost n) E (I 0) := by
  have eq := counter n s init
  have wide : LinftySVP.Algorithm.bits (s r.val) ≤ (w.env 0).width := eq ▸ address_word bound
  induction n generalizing s with
  | zero =>
    have off : ¬0 < s r.val := by omega
    rw [exit]
    exact ⟨_, Steps.whileDone off room wide, stable _ _ init,
      (SameOutside.refl E s).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have on : 0 < s r.val := by omega
    obtain ⟨v,first,out,fr,pre⟩ := step j s (Nat.lt_succ_self _) init
    have back := stable _ v out
    have test := counter _ _ back
    have small : j ≤ w.hi := by omega
    obtain ⟨z,rest,result,f,p⟩ := ih small back (fun i h => charge i (by omega))
      (fun i v h => step i v (by omega)) test (test ▸ address_word small)
    rw [charge j (Nat.lt_succ_self _)]
    exact ⟨z,Steps.whileMore on room wide first rest,result,(fr.update ctrl 1).trans f,
      prefixIn_whileMore on ctrl first pre p⟩

theorem fixed {I : ℕ → LinftySVP.Algorithm.Memory → Prop} (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (bound : n ≤ w.hi) (init : I n s) (counter : ∀ j v, I j v → v r.val = (j : ℤ))
    (stable : ∀ j v, I j v → I j (v.update ctl 1))
    (step : ∀ j v, j < n → I (j+1) v → Exact w b v k E (I j)) :
    Exact w (.whilePos r b) s (n*(k+3)+3) E (I 0) :=
  countdown (price := fun _ => k) (cost := fun i => i*(k+3)+3) room ctrl bound init
    counter stable (by simp) (fun j _ => by rw [Nat.succ_mul]; omega) step

end Clock

end CVPRelease.RouteKeysRAM
