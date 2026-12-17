import ExactCVP.ReleaseIssuedClipHandoff

/-!
# Relocated code and exact stopping times

To match the structured prefix with the intermediate raw-vector visit,
cut the caller immediately after the last restore instruction. Two live
returns past this cut must agree in both count and state. Extension back
to the caller preserves every intermediate distribution.
-/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State run step run_add run_one run_halted)
open LinftySVP.Algorithm.Structured (At fragment fragment_length fragment_seq)
open LinftySVP.Layered.Main (Window Text lowered ctl)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Call Plan)

def tailProgram (pc : ℕ) := fragment ctl (lowered text) pc
def program (pc : ℕ) (S : Program) : Program :=
  Issued.program pc S ++ tailProgram (pc + (Issued.program pc S).length)

theorem tail_image (pc : ℕ) :
    tailProgram pc = copyProgram pc ++ ClipRAM.finishProgram (pc+13) := by
  change fragment ctl (.seq (lowered adapter) (lowered ClipRAM.finishText)) pc = _
  rw [fragment_seq, copy_size]
  rfl

theorem tail_length (pc : ℕ) : (tailProgram pc).length = 192 := by
  rw [tailProgram, fragment_length, size]

theorem program_length (pc : ℕ) (S : Program) :
    (program pc S).length = 444 + 16 * S.length := by
  rw [program,List.length_append,tail_length,Issued.program_length]
  omega

theorem embedded (before S after : Program) :
    At (before ++ program before.length S ++ after) before.length (program before.length S) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable {P H : Program} {x a y v : State} {i j k B : ℕ}
  {t : Text} {W : Window} {E : Finset ℕ}

theorem pure_eq (eq : PMF.pure a = PMF.pure y) : a = y := by
  apply (PMF.mem_support_pure_iff _ _).mp
  rw [← eq]
  simp

theorem terminal_le (first : run P i x = PMF.pure a) (live : a.halted = false)
    (endPC : P.length ≤ a.pc) (last : run P j x = PMF.pure y)
    (alive : y.halted = false) : j ≤ i := by
  by_contra! lt
  have stop : step P a = PMF.pure {a with halted := true} := by
    simp [step, FasterSVP.RAM.step, live, List.getElem?_eq_none endPC]
  rw [show j = i + (1 + (j-i-1)) by omega, run_add, first, PMF.pure_bind,
    run_add, run_one, stop, PMF.pure_bind, run_halted _ _ _ rfl] at last
  rw [← pure_eq last] at alive
  contradiction

/-- Identify the exact prefix witness with a given live exit of the cut host. -/
theorem synchronize {post : Memory → Prop}
    (cert : Runs W t x.mem B E post) (live : x.halted = false)
    (here : At P x.pc (fragment ctl (lowered t) x.pc))
    (limit : P.length ≤ x.pc + (lowered t).size)
    (law : run P k x = PMF.pure y) (alive : y.halted = false) (endPC : P.length ≤ y.pc) :
    ExactRun W t x.mem y.mem k E := by
  obtain ⟨mem,j,steps,_,_,fr,pre⟩ := cert
  obtain ⟨v,eq,pc,running,span⟩ := steps x rfl
  have path := (span P live here _ le_rfl).run
  have endV : P.length ≤ v.pc := pc.symm ▸ limit
  have jk := le_antisymm (terminal_le law alive endPC path (running live))
    (terminal_le path (running live) endV law alive)
  subst j
  have same := pure_eq (path.symm.trans law)
  subst v mem
  exact ⟨steps,fr,pre⟩

/-- Retain the exact sum of instruction costs and all prefix bounds. -/
theorem billed (path : ExactRun W t x.mem y.mem k E)
    (det : RSA.Machine.Primitives.coinFree (lowered t) = true)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered t) x.pc))
    (law : run P k x = PMF.pure y) (bound : k ≤ B) :
    QueryRAM.Returned W P x y t k B E := by
  obtain ⟨v,_,pc,alive,span⟩ := path.steps x rfl
  have all := span P live here
  have same := pure_eq ((all _ le_rfl).run.symm.trans law)
  subst v
  exact ⟨pc,alive live,bound,law,QueryRAM.billed path det live here law (alive live),
    all,path.writes,path.writes P x rfl live here,path.frame,by
      rw [QueryRAM.charge_eq]
      exact (all y.pc pc.ge).time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

variable {m n q d b z o u w : ℕ} {e : ℤ} {A : Basis m n} {X : Mat m n}
  {c : Call m n} {reply : Option (Coeff n)}

/-- The MatVec visit and the restored exit occur on the very path whose
actual count witnesses the location-independent write prefix. -/
theorem finish_placed (lay : ClipRAM.FinishLayout W q d b z o m n)
    (ready : Ready q d b z o u w e X c reply x.mem) (scaled : ClipRAM.Scaled A X e)
    (hx : Edge.FitsTable w X) (he : LinftySVP.Algorithm.bits e ≤ w)
    (hw : 3*w ≤ W.width)
    (wide : ClipRAM.width (MatVec.outWidth w n) m n u ≤ (W.env 0).width)
    (live : x.halted = false) (here : At H x.pc (ClipRAM.finishProgram x.pc)) :
    let raw := (Plan.ask c).finish reply
    let tail := ClipRAM.afterTicks m n u (Moves.inside A u raw)
    ∃ a y k, run H k x = PMF.pure a ∧ a.pc = x.pc+96 ∧ a.halted = false ∧
      Edge.RowAt a.mem o raw ∧ run H tail a = PMF.pure y ∧
      ExactRun W ClipRAM.finishText x.mem y.mem (k+tail) (ClipRAM.finishWrites z o m n) ∧
      QueryRAM.Returned W H x y ClipRAM.finishText (k+tail)
        (ClipRAM.finishBudget w m n u) (ClipRAM.finishWrites z o m n) ∧
      ClipRAM.Finished q d b z o u w e A X raw y.mem := by
  intro raw tail
  let P := H.take (x.pc+179)
  have short : At P x.pc (ClipRAM.finishProgram x.pc) := by
    intro i hi
    rw [ClipRAM.finishProgram, fragment_length, ClipRAM.finish_size] at hi
    unfold P
    rw [List.getElem?_take, ite_eq_left (by omega : x.pc+i < x.pc+179)]
    exact here i hi
  have link : At H 0 P := by
    intro i hi
    unfold P at *
    rw [List.length_take] at hi
    rw [Nat.zero_add, List.getElem?_take, ite_eq_left (by omega : i < x.pc+179)]
  obtain ⟨a,y,k,dec,_,full,bound,_,pc,alive,out,_,_⟩ :=
    ClipRAM.finish_placed lay ready.input ready.original scaled hx he hw wide live short le_rfl
  have lim : P.length ≤ x.pc+179 := by
    unfold P
    rw [List.length_take]
    exact min_le_left ..
  have ex := synchronize (ClipRAM.finish_run lay ready.input ready.original scaled hx he hw wide)
    live short lim full.run alive (pc.symm ▸ lim)
  have first : run H k x = PMF.pure a :=
    (Input.run_extension full.run alive link (Nat.le_add_right ..)).trans dec.execution
  have last : run H (k+tail) x = PMF.pure y :=
    (Input.run_extension full.run alive link le_rfl).trans full.run
  refine ⟨a,y,k,first,dec.pc,dec.live,dec.result,?_,ex,
    billed ex ClipRAM.finish_clean live here last bound,out⟩
  rw [run_add,first,PMF.pure_bind] at last
  exact last

end CVPRelease.IssuedClip
