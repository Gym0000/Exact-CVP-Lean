import ExactCVP.ReleaseRoundStartCode

/-! # One window and one deterministic return for all three fragments -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open Edge (ExactRun)
open ColdCache (finish window width)

variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}

private theorem liftBlock {U W : Window} {os : Ops} {u v : Memory} {E : Finset ℕ}
    (hi : U.hi ≤ W.hi) (wide : (U.env 0).width ≤ (W.env 0).width)
    (safe : safeBlock U os u) (targets : writesIn E os u) (out : evalBlock os u = v) :
    ExactRun W (block os) u v os.length E := by
  have changeWindow {ops : Ops} {mem : Memory} (ok : safeBlock U ops mem) :
      safeBlock W ops mem := by
    induction ops generalizing mem with
    | nil => trivial
    | cons op ops ih =>
      exact ⟨ok.1, ⟨fun i h => (ok.2.1.1 i h).trans_le hi,
        fun i h => (ok.2.1.2 i h).trans wide⟩, ih ok.2.2⟩
  rw [← out]
  exact ExactRun.ofBlock os (changeWindow safe) targets

theorem window_room (B : Basis m n) (t : Fin m → ℚ) (u : Memory) (hf : 265 ≤ f) :
    let W := window f m n (width B t u)
    258 ≤ W.hi ∧ copyWidth m n f + 11 ≤ (W.env 0).width := by
  intro W
  have top : f ≤ W.hi := by
    change f ≤ finish f m n
    rw [ColdCache.finish_eq]
    omega
  have wire : 4 ≤ width B t u := by rw [width,Wire.cvpBits_length]; omega
  have en : (W.env 0).width = 3 * GramActual.field m n (width B t u) + W.hi.size + 2 := by
    rw [Window.env, Nat.max_zero]
    rfl
  have := Nat.size_le_size top
  have := Nat.le_mul_of_pos_left (m+2*width B t u) (show 0 < n+1 by omega)
  have := Nat.le_mul_of_pos_left (n+1) (show 0 < n+1 by omega)
  rw [en,GramActual.field,copyWidth]
  omega

/-- Both intermediate states are actual states of the enclosing program. -/
structure Stages (P : Program) (s a b z : State) (p q f : ℕ)
    (B : Basis m n) (t : Fin m → ℚ) : Prop where
  input : ColdCache.Input p q f B t s.mem
  site : At P s.pc (program s.pc)
  live : s.halted = false
  cache : ColdCache.Execution P s a p q f (width B t s.mem) B t
  root : TurnStack.Paid P TurnStack.init 258 0 {20,21,257} a b
  zero : b.mem 257 = 0
  copy : ScheduleRAM.Return P (Transfers.ops links) (copyWidth m n f) 5
    (Transfers.touched links) b z
  bank : Transfers.loaded links b.mem z.mem

theorem stages (h : ColdCache.Input p q f B t s.mem) (full : LinearIndependent ℚ B.col)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ a b z, Stages P s a b z p q f B t := by
  obtain ⟨first,middle,last⟩ := sites here
  obtain ⟨a,ca⟩ := ColdCache.placed h full live first
  have out := ca.result.resident
  have ent : TurnStack.Entry (finish f m n) a.mem := ⟨out.high,out.cursor,out.clean⟩
  obtain ⟨b,rt,zero,_,_⟩ := TurnStack.root (P := P) ent ca.live (by rw [ca.next]; exact middle)
  have bound := bounded ((rt.frame 241 (by decide)).trans out.rows)
    ((rt.frame 240 (by decide)).trans out.rank) ((rt.frame 221 (by decide)).trans out.matrixPtr)
    ((rt.frame 222 (by decide)).trans out.targetPtr)
    (Nat.le_of_add_right_le h.matrixEnd) (Nat.le_of_add_right_le h.targetEnd)
  obtain ⟨z,mv,_,bank⟩ := Transfers.execute (P := P) valid bound rt.live
    (by rw [rt.next,ca.next]; exact last)
  exact ⟨a,b,z,h,here,live,ca,rt,zero,mv,bank⟩

namespace Stages
variable (e : Stages P s a b z p q f B t)
include e

theorem exactPath :
    ExactRun (window f m n (width B t s.mem)) text s.mem z.mem (ticks m n) (writes f m n) := by
  obtain ⟨hi,wide⟩ := window_room B t s.mem e.input.high
  have root := e.root.checked
  have copy := e.copy.checked
  have left := liftBlock (U := TurnStack.win 258 0) hi
    (le_trans (show ((TurnStack.win 258 0).env 0).width ≤ copyWidth m n f + 11 from
      Nat.le_add_left 11 _) wide) root.safe root.targets root.out
  have right := liftBlock (U := ScheduleRAM.window (copyWidth m n f)) hi
    ((ScheduleRAM.operand_width _).le.trans wide) copy.safe copy.targets copy.out
  exact (e.cache.exactPath.enlarge Finset.subset_union_left).seq
    ((left.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
      (right.enlarge (Finset.subset_union_right.trans Finset.subset_union_right)))

theorem deterministic : run P (ticks m n) s = PMF.pure z := by
  rw [ticks, e.cache.continue, show 3 = TurnStack.init.length from rfl, e.root.resume, e.copy.run_eq]

theorem charged : CacheRAM.Charged (window f m n (width B t s.mem)) P s z text 247
    (ticks m n) (writes f m n) (fun v => v = z.mem) := by
  obtain ⟨u,r⟩ := CacheRAM.charge (post := fun v => v = z.mem)
    e.exactPath rfl size e.live e.site
  have h : z ∈ (run P (ticks m n) s).support := by rw [e.deterministic]; simp
  rw [r.deterministic, PMF.mem_support_pure_iff] at h
  exact h.symm ▸ r

theorem billed : DenomRAM.Billed P s z (ticks m n) :=
  QueryRAM.billed e.exactPath clean e.live e.site e.deterministic e.copy.live

theorem resume (k : ℕ) : run P (ticks m n + k) s = run P k z := by
  rw [LinftySVP.Algorithm.run_add,e.deterministic,PMF.pure_bind]

end Stages

#print axioms stages
#print axioms Stages.exactPath
#print axioms Stages.charged
#print axioms Stages.billed
end CVPRelease.RoundStart
