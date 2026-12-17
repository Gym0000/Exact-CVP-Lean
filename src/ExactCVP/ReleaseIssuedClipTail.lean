import ExactCVP.ReleaseIssuedClipPlaced

/-! # A paid deterministic continuation at the actual issued return PC -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State bits run run_add)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Layered.Main (ctl lowered)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Call Plan)
open Issued (dst frontier read)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n b q r p z o u w T k : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s x v : State} {μ : PMF (Exit Mark)} {y : Exit Mark} {c : Call m n}
  {reply : Option (Coeff n)}

/-- The observation for the final distribution uses the restored physical
output pointer. It does not use the mathematical answer or the input base. -/
def output (n : ℕ) (t : ℕ → ℤ) : Coeff n := fun i => t ((t 214).toNat + i.val)

def value (A : Basis m n) (u : ℕ) (c : Call m n) (reply : Option (Coeff n)) : Coeff n :=
  Moves.clip A u ((Plan.ask c).finish reply)

/-- The first and second return states witness the input to MatVec and
the raw coefficient just before scoring, even if the latter is overwritten. -/
structure Tail (H : Program) (x v : State) (b q p z o u w : ℕ) (e : ℤ)
    (A : Basis m n) (X : Mat m n) (c : Call m n) (reply : Option (Coeff n)) (k : ℕ) : Prop where
  placed : At H x.pc (tailProgram x.pc)
  paid : QueryRAM.Returned (window p (length c) w m n u) H x v text k
    (budget w m n u) (writes z o m n)
  result : ClipRAM.Finished q (dst p (length c)) b z o u w e A X ((Plan.ask c).finish reply) v.mem
  split :
    let W := window p (length c) w m n u
    let raw := (Plan.ask c).finish reply
    let j := ClipRAM.afterTicks m n u (Moves.inside A u raw)
    ∃ t a i, k = 13 + (i+j) ∧
      QueryRAM.Returned W H x t adapter 13 13 copies ∧
      Ready q (dst p (length c)) b z o u w e X c reply t.mem ∧
      At H t.pc (ClipRAM.finishProgram t.pc) ∧
      run H i t = PMF.pure a ∧ a.pc = t.pc+96 ∧ a.halted = false ∧
      Edge.RowAt a.mem o raw ∧ run H j a = PMF.pure v ∧
      QueryRAM.Returned W H t v ClipRAM.finishText (i+j)
        (ClipRAM.finishBudget w m n u) (ClipRAM.finishWrites z o m n)

theorem Tail.output_eq (h : Tail H x v b q p z o u w e A X c reply k) :
    output n v.mem = value A u c reply := by
  unfold output
  rw [h.result.sources.dest,Int.toNat_natCast]
  exact funext h.result.output

theorem Tail.next (h : Tail H x v b q p z o u w e A X c reply k) :
    v.pc = x.pc + 192 := h.paid.pc

theorem placed (h : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ)
    (hy : y ∈ μ.support) (lay : Layout b q r p z o m n)
    (reserve : Reserved m b z u o e s.mem) (rep : QueryRAM.Represents X e A)
    (site : At H y.state.pc (tailProgram y.state.pc)) :
    ∃ v k, Tail H y.state v b q p z o u (payloadWidth e X c) e A X c (read n y.state.mem) k := by
  let w := payloadWidth e X c

  have block : At H y.state.pc
      (fragment ctl (lowered (.seq adapter ClipRAM.finishText)) y.state.pc) := site
  have live := (h.exit hy).2.2.2.1
  obtain ⟨mem,path,ready⟩ := handoff h hy lay reserve
  obtain ⟨t,eq,pc,alive,span⟩ := path.steps y.state rfl
  subst mem
  have first := (span H live block.first _ le_rfl).run
  have copy := billed path copy_clean live block.first first le_rfl
  have here : At H t.pc (ClipRAM.finishProgram t.pc) := by rw [pc]; exact block.second
  obtain ⟨hx,he⟩ := input_width h.positive X c
  obtain ⟨hw,wide⟩ := ClipRAM.finish_width (frontier p (length c)) w m n u
  obtain ⟨a,v,i,raw,atRaw,running,row,rest,ex,paid,out⟩ :=
    finish_placed (lay.finish (run_cap h)) ready ⟨h.positive,rep⟩ hx he hw wide (alive live) here
  have whole := (path.enlarge (show copies ⊆ writes z o m n from Finset.subset_union_left)).seq
    (ex.enlarge Finset.subset_union_right)
  have full := billed whole deterministic live site ((copy.resume _).trans paid.law)
    (Nat.add_le_add_left paid.steps 13)
  exact ⟨v,_,site,full,out,t,a,i,rfl,copy,ready,here,raw,atRaw,running,row,rest,paid⟩

/-- The suffix location follows from the actual exit of the issued run. -/
theorem placed_exit (h : Issued.Run H S s b q r p e c.multiplier X c.change c.query T μ)
    (hy : y ∈ μ.support) (lay : Layout b q r p z o m n)
    (reserve : Reserved m b z u o e s.mem) (rep : QueryRAM.Represents X e A)
    (site : At H s.pc (program s.pc S)) :
    ∃ v k, Tail H y.state v b q p z o u (payloadWidth e X c) e A X c (read n y.state.mem) k := by
  apply placed h hy lay reserve rep
  rw [(h.exit hy).2.2.1]
  exact site.right

/-- L is the exclusive code endpoint. The price includes all thirteen
adapter instructions and all arithmetic branches, with the same data and code window. -/
def fee (p l L w m n u : ℕ) :=
  QueryRAM.charge (frontier p l) L (window p l w m n u).width (budget w m n u)

def endPC (pc sz : ℕ) := pc + (444 + 16*sz)

def price (p pc sz m n w f l u T : ℕ) :=
  Issued.price p pc sz m n w f l T + fee p l (endPC pc sz) (width w f l) m n u

theorem fee_eq (p l L w m n u : ℕ) :
    fee p l L w m n u = ClipRAM.tickPrice (frontier p l) L (MatVec.outWidth w n) m n u *
      (13 + ClipRAM.finishBudget w m n u) := by
  exact QueryRAM.charge_eq (window p l w m n u) L (budget w m n u)

theorem budget_le_fee {L l : ℕ} : budget w m n u ≤ fee p l L w m n u :=
  Issued.charge_ge ..

theorem Tail.time (h : Tail H x v b q p z o u w e A X c reply k) :
    v.time ≤ x.time + fee p (length c) v.pc w m n u := h.paid.time

end CVPRelease.IssuedClip
