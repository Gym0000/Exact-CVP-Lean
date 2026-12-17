import ExactCVP.ReleaseTurnWinnerGrid

/-!
# End-to-end fallthrough for one already resident trial

This composition exercises all three fragments in one host. The row and
frontier are live before the prologue and no dispatch is needed.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add bits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open ScoreFold (Row)
open FlagImage (Local)
open CVPBase.Distance (key)

variable {m n p q w F R u : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {z : Row n} {v a : Memory} {s : State} {P : Program} {U : Tiny.Change n}

def singleText : Text := .seq initText (.seq text finishText)
def singleCode (pc : ℕ) : Program := fragment ctl (lowered singleText) pc

theorem single_length (pc : ℕ) : (singleCode pc).length = 68 := by
  rw [singleCode,fragment_length]; rfl

theorem Initialized.args (init : Initialized v a) (h : Args F w p q B t z v) :
    Args F w p q B t z a := by
  have fr : SameOutside writes v a := init.1.mono (by decide)
  exact ⟨h.data.frame fr,(init.1 217 (by decide)).trans h.ptr,preserve_row h.row fr,
    (init.1 225 (by decide)).trans h.free⟩

/-- Actual final cells after all three blocks, retaining the winning
coefficient address through the FINISH copies. -/
structure Single (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (z : Row n)
    (v a : Memory) : Prop where
  cache : Incumbent F w B t (some z) a
  source : a 202 = (z.1 : ℤ)
  dest : a 204 = (F : ℤ)
  clean : a 212 = (F : ℤ)
  saved : a 220 = v 220
  bank : ∀ i, 100 ≤ i → i < 200 → (i < 169 ∨ 171 < i) → a i = v i
  upper : ∀ i, 220 ≤ i → i < 256 → a i = v i
  high : ∀ i, 257 ≤ i → a i = v i

theorem single_post {j : Memory} (init : Initialized v j)
    (out : Post F w p q B t none z j a) {b : Memory} (sent : Sent a b) :
    Single F w B t z v b := by
  have fr : SameOutside (writes.erase 220 ∪ finishWrites) v b :=
    (init.1.mono (show initWrites ⊆ writes.erase 220 by decide)).trans out.finalFrame
      |>.union_trans sent.frame
  have same (i : ℕ) (hi : 257 ≤ i) : b i = v i := by
    apply fr
    simp only [Finset.mem_union,Finset.mem_erase,mem_writes,finishWrites,Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have cache := out.install
  refine ⟨.present ((sent.frame 169 (by decide)).trans cache.tag)
    ((sent.frame 170 (by decide)).trans cache.ptr) ((sent.frame 171 (by decide)).trans cache.val)
    (sent.resident (cache.row _ rfl)),sent.row.trans cache.ptr,sent.frontier.trans out.frontier,
    (sent.frame 212 (by decide)).trans out.frontier,fr 220 (by decide),?_,?_,same⟩
  all_goals
    intro i lo hi
    try intro other
    apply fr
    simp only [Finset.mem_union,Finset.mem_erase,mem_writes,finishWrites,Finset.mem_insert,
      Finset.mem_singleton]
    omega

/-- No extra entry hypotheses on the old cache, old output words, or scratch. -/
theorem single (h : Args F w p q B t z s.mem) (changeData : ChangeAt R F u U s.mem)
    (well : WellFormed s) (live : s.halted = false) (here : At P s.pc (singleCode s.pc)) :
    ∃ b, run P (m*(10*n+17)+35) s = PMF.pure b ∧ b.pc = s.pc+68 ∧
      Local P s b (27 + fee F (s.pc+66) w (bits (s.mem 220)) m n + finishFee F.size) ∧
      Single F w B t z s.mem b.mem ∧ ChangeAt R F u U b.mem ∧
      SearchFork.Output R F.size U z.2 b := by
  obtain ⟨a,pro,mv₁,_,empty⟩ := prologue live here.first
  have site : At P a.pc (code a.pc) := by rw [pro.next]; exact here.second.first
  have saved : bits (a.mem 220) ≤ bits (s.mem 220) := by rw [empty.1 220 (by decide)]
  have prev : Incumbent F w B t none a.mem := empty.history.cache
  obtain ⟨c,exec,mv₂,out⟩ := placed (empty.args h) prev saved mv₁.live site
    (show a.pc+63 ≤ s.pc+66 by rw [pro.next])
  have endSite : At P c.pc (finishCode c.pc) := by
    rw [exec.next,pro.next]; exact here.second.second
  have inv : Invariant F w B t (some z.2) c.mem := ⟨_,out.install,rfl⟩
  obtain ⟨b,mv₃,pc,sent,run₂,table,result⟩ := finish inv out.frontier
    ((empty.change changeData).update out) le_rfl (mv₂.well (mv₁.well well)) mv₂.live endSite
  refine ⟨b,?_,by rw [pc,exec.next,pro.next],(mv₁.join mv₂).join mv₃,
    single_post empty out sent,table,result⟩
  have count : m*(10*n+17)+35 = 3 + (ticks m none z + 2) := by rw [ticks_empty]; omega
  rw [count,run_add,pro.run_eq,PMF.pure_bind,run_add,exec.run_eq,PMF.pure_bind,run₂]

#print axioms singleText
#print axioms singleCode
#print axioms single_length
#print axioms Initialized.args
#print axioms single_post
#print axioms single

end CVPRelease.TurnWinner
