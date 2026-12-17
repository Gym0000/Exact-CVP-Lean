import ExactCVP.ReleaseShiftBlockTrace

/-!
# Retaining read certificates through composition

The extra conjunct uses the very same dynamic count as the library run,
including each reset of the control cell. Projection to Compose.Runs
does not change the text, frame, fuel, or result predicate.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def Checked (W : Window) (t : Text) (m : Memory) (ticks : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ u k, Steps W t m u k ∧ k ≤ ticks ∧ post u ∧ SameOutside E m u ∧
    PrefixIn t m k E ∧ ReadsIn W t m k

namespace Checked

variable {W : Window} {m : Memory} {t b : Text} {k j : ℕ} {E F : Finset ℕ}
    {post next : Memory → Prop}

theorem runs (h : Checked W t m k E post) : Runs W t m k E post := by
  obtain ⟨u,l,path,le,out,fr,pre,_⟩ := h
  exact ⟨u,l,path,le,out,fr,pre⟩

theorem mono (h : Checked W t m k E post) (sub : E ⊆ F) (budget : k ≤ j)
    (value : ∀ u, SameOutside E m u → post u → next u) : Checked W t m j F next := by
  obtain ⟨u,l,path,le,out,fr,pre,reads⟩ := h
  exact ⟨u,l,path,le.trans budget,value u fr out,frame_mono fr sub,prefixIn_mono pre sub,reads⟩

theorem result (h : Checked W t m k E post)
    (value : ∀ u, SameOutside E m u → post u → next u) : Checked W t m k E next :=
  h.mono (Finset.Subset.refl E) le_rfl value

theorem seq (first : Checked W t m k E post)
    (second : ∀ u, SameOutside E m u → post u → Checked W b u j F next) :
    Checked W (.seq t b) m (k+j) (E ∪ F) next := by
  obtain ⟨u,l,path,le,out,fr,pre,reads⟩ := first
  obtain ⟨v,n,tail,le',out',fr',pre',reads'⟩ := second u fr out
  exact ⟨v,l+n,path.seq tail,Nat.add_le_add le le',out',frame_union_trans fr fr',
    prefixIn_seq path pre pre', ReadsIn.seq path reads reads'⟩

theorem seq_same (first : Checked W t m k E post)
    (second : ∀ u, SameOutside E m u → post u → Checked W b u j E next) :
    Checked W (.seq t b) m (k+j) E next := by
  simpa only [Finset.union_self] using first.seq second

theorem atom (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp W m (op.lower bank 0)) (written : (op.lower bank 0).writeAddress m ∈ E)
    (value : post ((op.lower bank 0).eval m false)) :
    Checked W (.atom op) m 1 E post := by
  refine ⟨_,1,Steps.atom op det safe,le_rfl,value,?_,prefixIn_atom op written,ReadsIn.atom safe⟩
  intro a ha
  exact (op.lower bank 0).eval_preserves m false a (fun eq => ha (eq ▸ written))

theorem block (ops : Ops) (safe : safeBlock W ops m) (written : writesIn E ops m)
    (value : post (evalBlock ops m)) :
    Checked W (LinftySVP.Layered.block ops) m ops.length E post :=
  ⟨_,ops.length,Steps.block ops safe,le_rfl,value,evalBlock_frame written,
    prefixIn_block ops safe written, ReadsIn.ops ops safe⟩

theorem whilePos {r : Fin 256} {n ticks : ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (init : I n m)
    (test : ∀ l s, I l s → (0 < s r.val ↔ l ≠ 0) ∧ bits (s r.val) ≤ (W.env 0).width)
    (round : ∀ l s, I (l+1) s → Checked W b s ticks E (fun u => I l (u.update ctl 1)))
    (exit : ∀ s, I 0 s → post (s.update ctl 1)) :
    Checked W (.whilePos r b) m (n*(ticks+3)+3) E post := by
  induction n generalizing m with
  | zero =>
    obtain ⟨guard,wide⟩ := test 0 m init
    have off : ¬0 < m r.val := fun h => guard.mp h rfl
    exact ⟨_,3,Steps.whileDone off room wide,by simp,exit m init,
      (SameOutside.refl E m).update ctrl 1, prefixIn_whileDone off ctrl,ReadsIn.done off wide⟩
  | succ l ih =>
    obtain ⟨guard,wide⟩ := test (l+1) m init
    have on := guard.mpr (Nat.succ_ne_zero _)
    obtain ⟨u,a,path,ha,out,fr,pre,reads⟩ := round l m init
    obtain ⟨v,c,tail,hc,out',fr',pre',reads'⟩ := ih out
    refine ⟨v,1+a+2+c,Steps.whileMore on room wide path tail,?_,out',
      (fr.update ctrl 1).trans fr', prefixIn_whileMore on ctrl path pre pre',
      ReadsIn.more on wide path reads reads'⟩
    rw [Nat.succ_mul]
    omega

theorem countdown {r : Fin 256} {n ticks : ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (hi : n ≤ W.hi) (init : I n m)
    (counter : ∀ l s, I l s → s r.val = (l : ℤ))
    (stable : ∀ l s, I l s → I l (s.update ctl 1))
    (round : ∀ l s, l < n → I (l+1) s → Checked W b s ticks E (I l)) :
    Checked W (.whilePos r b) m (n*(ticks+3)+3) E (I 0) := by
  apply whilePos (I := fun l s => l ≤ n ∧ I l s) room ctrl ⟨le_rfl,init⟩
  · intro l s h
    rw [counter l s h.2]
    exact ⟨by omega,address_word (h.1.trans hi)⟩
  · rintro l s ⟨hl,h⟩
    exact (round l s hl h).result fun u _ hu => ⟨by omega,stable l u hu⟩
  · exact fun s h => stable 0 s h.2

end Checked

#print axioms Checked.runs
#print axioms Checked.countdown

end CVPRelease.ShiftBlock
