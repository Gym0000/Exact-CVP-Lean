import ExactCVP.ReleaseMiddleMemory

/-! Exact paths for the compiler's loop transfers. The two data-dependent
branches use a positive loop with an explicit guard reset in its body. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {r : Fin 256} {body : Text} {m : Memory} {E : Finset ℕ}
    {k j : ℕ} {post next : Memory → Prop}

theorem stop_exact (room : 256 < w.hi) (ctrl : ctl ∈ E) (zero : m r.val = 0)
    (done : post (m.update ctl 1)) :
    Exact w (.whilePos r body) m 3 E post := by
  have off : ¬0 < m r.val := by omega
  have wide : bits (m r.val) ≤ (w.env 0).width := by rw [zero]; exact Nat.zero_le _
  exact ⟨_, Steps.whileDone off room wide, done,
    (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩

theorem more_exact (room : 256 < w.hi) (ctrl : ctl ∈ E) (on : 0 < m r.val)
    (wide : bits (m r.val) ≤ (w.env 0).width) (step : Exact w body m k E post)
    (tail : ∀ v, post v → Exact w (.whilePos r body) (v.update ctl 1) j E next) :
    Exact w (.whilePos r body) m (1+k+2+j) E next := by
  obtain ⟨v,path,h,fr,pre⟩ := step
  obtain ⟨z,rest,value,fr',pre'⟩ := tail v h
  exact ⟨z, Steps.whileMore on room wide path rest, value,
    (fr.update ctrl 1).trans fr', prefixIn_whileMore on ctrl path pre pre'⟩

theorem once_exact (room : 256 < w.hi) (ctrl : ctl ∈ E) (on : 0 < m r.val)
    (wide : bits (m r.val) ≤ (w.env 0).width) (step : Exact w body m k E post)
    (reset : ∀ v, post v → v r.val = 0) (done : ∀ v, post v → next (v.update ctl 1)) :
    Exact w (.whilePos r body) m (1+k+2+3) E next := by
  refine more_exact room ctrl on wide step ?_
  intro v hv
  have ne : r.val ≠ ctl := ne_of_lt r.isLt
  refine stop_exact room ctrl (by simp [ne, reset v hv]) ?_
  simpa using done v hv

end CVPRelease.Middle
