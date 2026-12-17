import ExactCVP.ReleaseBurstTrace

/-! The step index is the length of the actual clock trace. Every rule
threads one execution through both the address and the value proofs. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

open Slots (Access blockAccess)

variable {w : Window} {a z : Memory} {t t' : Text} {E F : Finset ℕ}
variable {xs ys : List Access} {post next : Memory → Prop}

structure Checked (w : Window) (t : Text) (a : Memory) (xs : List Access)
    (E : Finset ℕ) (post : Memory → Prop) : Prop where
  path : Slots.Exact w t a xs.length E post
  trace : TraceIn t a xs

theorem block_length (ops : Ops) (a : Memory) :
    (blockAccess ops a).length = ops.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih => simp only [blockAccess, List.length_cons, ih]

theorem Checked.block (ops : Ops) (localOps : LocalOps ops)
    (safe : safeBlock w ops a) (written : writesIn E ops a)
    (value : post (evalBlock ops a)) (obs : blockAccess ops a = xs) :
    Checked w (LinftySVP.Layered.block ops) a xs E post := by
  subst xs
  exact ⟨by rw [block_length]; exact Slots.Exact.block ops safe written value, block_trace ops safe localOps⟩

theorem Checked.mono (first : Checked w t a xs E post) (sub : E ⊆ F)
    (value : ∀ v, SameOutside E a v → post v → next v) : Checked w t a xs F next :=
  ⟨first.path.mono sub value, first.trace⟩

theorem Checked.seq (first : Checked w t a xs E post) (ys : List Access) (sub : E ⊆ F)
    (second : ∀ v, SameOutside E a v → post v → Checked w t' v ys F next) :
    Checked w (.seq t t') a (xs ++ ys) F next := by
  obtain ⟨v,path,r,fr,pre⟩ := first.path
  have rest := second v fr r
  refine ⟨?_, first.trace.seq path rest.trace⟩
  obtain ⟨u,tail,result,fr',pre'⟩ := rest.path
  rw [List.length_append]
  exact ⟨u,path.seq tail,result,(fr.mono sub).trans fr',
    prefixIn_mono (prefixIn_seq path pre pre') (Finset.union_subset sub (Finset.Subset.refl _))⟩

variable {r : Fin 256} {body : Text}

theorem Checked.done (low : LocalReg r.val) (off : ¬0 < a r.val) (room : ctl < w.hi)
    (wide : bits (a r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E) (value : post (a.update ctl 1)) :
    Checked w (.whilePos r body) a [.other,.other,.other] E post :=
  ⟨⟨_, Steps.whileDone off room wide, value, (SameOutside.refl _ a).update ctrl 1,
      prefixIn_whileDone off ctrl⟩, trace_done low off⟩

theorem Checked.more (low : LocalReg r.val) (on : 0 < a r.val) (room : ctl < w.hi)
    (wide : bits (a r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E)
    (first : Checked w body a xs E post) (sub : E ⊆ F)
    (rest : ∀ v, SameOutside E a (v.update ctl 1) → post v →
      Checked w (.whilePos r body) (v.update ctl 1) ys F next) :
    Checked w (.whilePos r body) a (.other :: (xs ++ ([.other,.other] ++ ys))) F next := by
  obtain ⟨v,path,r₀,fr,pre⟩ := first.path
  have fr' := fr.update ctrl (1 : ℤ)
  have last := rest v fr' r₀
  refine ⟨?_, trace_more low on first.trace path last.trace⟩
  obtain ⟨u,tail,result,frame,pre'⟩ := last.path
  have len : (Access.other :: (xs ++ ([.other,.other] ++ ys))).length =
      1 + xs.length + 2 + ys.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  rw [len]
  exact ⟨u,Steps.whileMore on room wide path tail,result,(fr'.mono sub).trans frame,
    prefixIn_whileMore on (sub ctrl) path (prefixIn_mono pre sub) pre'⟩

/-- The seventeen body clocks are independent of the arrival side. -/
def rowTrace (p q : ℕ) : List Access :=
  [.other,.read p,.other,.other,.other,.other,
   .write q,.other,.write (q+1),.other,.write (q+2),.other,
   .other,.other,.other,.other,.other]

def remaining (p q : ℕ) : ℕ → List Access
  | 0 => [.other,.other,.other]
  | n+1 => .other :: (rowTrace p q ++ ([.other,.other] ++ remaining (p+1) (q+3) n))

def schedule (p q n : ℕ) : List Access :=
  [.other,.other,.other,.other,.other] ++ remaining p q n

theorem remaining_length (p q n : ℕ) : (remaining p q n).length = 20*n+3 := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [remaining, List.length_cons, List.length_append, List.length_append, ih,
      show (rowTrace p q).length = 17 from rfl]
    simp only [List.length_cons, List.length_nil]
    omega

theorem schedule_length (p q n : ℕ) : (schedule p q n).length = ticks n := by
  simp only [schedule, List.length_append, List.length_cons, List.length_nil, remaining_length,
    ticks]
  omega

end CVPRelease.Burst

