import ExactCVP.ReleaseDirectPickBudget

/-! # One fixed library suffix for the caller with refresh -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

open LinftySVP.Algorithm.Structured.Op (instruction eval)
open LinftySVP.Algorithm (run_add)

def suffix : Text := .seq (block (Transfers.ops links)) text

def suffixWrites (D : Site) (u n : ℕ) := Transfers.touched links ∪ writes D u n

theorem suffix_clean : coinFree (lowered suffix) = true := rfl
theorem suffix_size : (lowered suffix).size = 150 := rfl

theorem suffix_code (pc : ℕ) :
    fragment ctl (lowered suffix) pc = refresh pc ++ program (pc+5) := by
  change fragment ctl (.seq (lowered (block (Transfers.ops links))) (lowered text)) pc = _
  rw [fragment_seq]
  rfl

theorem cold_code (pc : ℕ) :
    cold pc = ListFuel.program pc ++ fragment ctl (lowered suffix) (pc+790) := by
  rw [suffix_code]
  rfl

variable {m n u w k : ℕ} {D : Site} {s v e z : State} {H : Program}
  {plan : Plan} {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)}

theorem refresh_path (h : Sources D m n v.mem) (b : Bounds D m n u)
    (r : Refresh D m n H v e) :
    ExactRun (window D u m n w) (block (Transfers.ops links)) v.mem e.mem 5
      (Transfers.touched links) := by
  let W := window D u m n w
  have top : finish D u n ≤ W.hi := le_rfl
  have hi := b.high
  have mat := b.matrixEnd
  have tgt := b.targetEnd
  unfold finish at top
  have hm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have hn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have hx : addressBits D.matrix ≤ (W.env 0).width := address_word (by omega)
  have ht : addressBits D.target ≤ (W.env 0).width := address_word (by omega)
  have ok : safeBlock W (Transfers.ops links) v.mem := by
    simp [Transfers.ops,links,Transfers.op,safeBlock,safeOp,
      LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.stride,h.matrix,h.target,hm,hn,hx,ht]
    omega
  rw [← r.checked.out]
  exact ExactRun.ofBlock _ ok r.checked.targets

/-- The physical RAM run used by the complete caller and its suffix
library certificate share both endpoint states, the time origin and the
list-return memory. Only 165 to 168 are added to the picker write set. -/
theorem Chain.suffix_run (r : Chain plan D A t xs w k 5 H s v e z)
    (src : Sources D m n v.mem) :
    let E := suffixWrites D xs.length n
    let K := 5 + ticks xs.length m n
    run H K v = PMF.pure z ∧ z.pc = v.pc+150 ∧
    Runs (window D xs.length m n w) suffix v.mem K E
      (fun a => a = z.mem ∧ Result D A t xs a) ∧
    PrefixIn suffix v.mem K E ∧ SameOutside E v.mem z.mem ∧
    z.time ≤ v.time + (refreshPrice D m n + price D xs.length m n w (v.pc+5)) := by
  intro E K
  have mv : Refresh D m n H v e :=
    (r.between.resolve_left (fun bad => by have := bad.1; omega)).2
  have path := ((refresh_path (w:=w) src r.pick.input.bounds mv).enlarge
    (F:=E) Finset.subset_union_left).seq (r.pick.exactRun.enlarge Finset.subset_union_right)
  have clock : e.time ≤ v.time + refreshPrice D m n := mv.paid
  have cost := r.pick.time
  rw [mv.next] at cost
  refine ⟨?_,by rw [r.pick.paid.next,mv.next],path.runs ⟨rfl,r.pick.result⟩,path.writes,
    path.frame,(cost.trans (Nat.add_le_add_right clock _)).trans_eq (Nat.add_assoc ..)⟩
  rw [show K = 5 + ticks xs.length m n from rfl,run_add,mv.run_eq,PMF.pure_bind,r.pick.paid.run_eq]

#print axioms suffix
#print axioms suffix_clean
#print axioms cold_code
#print axioms refresh_path
#print axioms Chain.suffix_run

end CVPRelease.DirectPick
