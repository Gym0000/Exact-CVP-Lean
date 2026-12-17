import ExactCVP.ReleaseCorrFuelRun

/-! # Placing and billing deterministic fragments

The instruction count is the actual return time of the path. In particular,
the Euclidean loop is never padded. We use the end of this fragment as the
code limit even when the caller has a very long continuation.
-/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.Algorithm (run_one deterministicState instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open GridRAM (image Regular ordinary moveJump)

variable {W : Window} {t : Text} {s u : Memory} {k j T : ℕ} {E : Finset ℕ}
  {P : Program} {x z v : State}

theorem one_step (reg : Regular t) (path : Steps W t x.mem u k)
    (live : x.halted = false) (here : At P x.pc (image t x.pc))
    (hj : j < k) (hv : v ∈ (run P j x).support) :
    ∃ i, P[v.pc]? = some i ∧ run P 1 v = PMF.pure (deterministicState v i) := by
  obtain ⟨w, _, _, alive, spans⟩ := path x rfl
  have law := (spans P live here _ le_rfl).run
  have on := GridRAM.live_prefix law (alive live) hj.le hv
  obtain ⟨i,hi,fetch⟩ := GridRAM.confined path rfl live here hj hv
  refine ⟨i,fetch,?_⟩
  rw [run_one]
  apply GridRAM.ordinary_step _ on fetch
  change i ∈ image t x.pc at hi
  rw [reg.shift] at hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have := List.all_eq_true.mp reg.plain r hr
  cases r <;> assumption

/-- Identify each fetched instruction and its cost in the actual memory
of its prefix, with equality for every partial sum. -/
theorem billed (reg : Regular t) (path : Steps W t x.mem u k)
    (live : x.halted = false) (here : At P x.pc (image t x.pc))
    (law : run P k x = PMF.pure z) : DenomRAM.Billed P x z k := by
  have det (l : ℕ) (hl : l ≤ k) : ∃ v, run P l x = PMF.pure v := by
    induction l with
    | zero => exact ⟨x,rfl⟩
    | succ l ih =>
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨i, _, hi⟩ := one_step reg path live here hl
        (show a ∈ (run P l x).support by rw [ha]; simp)
      exact ⟨_, by rw [run_add, ha, PMF.pure_bind, hi]⟩
  have states (l : ℕ) : ∃ v, l ≤ k → run P l x = PMF.pure v := by
    by_cases h : l ≤ k
    · obtain ⟨a,e⟩ := det l h
      exact ⟨a,fun _ => e⟩
    · exact ⟨x,fun hl => False.elim (h hl)⟩
  choose f hf using states
  have mem (i : ℕ) (hi : i ≤ k) : f i ∈ (run P i x).support := by rw [hf i hi]; simp
  have zero : f 0 = x := (PMF.mem_support_pure_iff _ _).mp (mem 0 (Nat.zero_le _))
  have last : f k = z := (PMF.mem_support_pure_iff _ _).mp (law ▸ mem k le_rfl)
  let op (j : ℕ) := P[(f j).pc]?.getD .halt
  have step (i : ℕ) (hi : i < k) : P[(f i).pc]? = some (op i) ∧
      run P 1 (f i) = PMF.pure (f (i+1)) ∧
      (f (i+1)).time = (f i).time + instructionCost (f i).mem (op i) := by
    obtain ⟨a, fetch, next⟩ := one_step reg path live here hi (mem i hi.le)
    have eq : op i = a := by simp [op, fetch]
    have h := hf (i+1) hi
    rw [run_add, hf i hi.le, PMF.pure_bind] at h
    have move : f (i+1) = deterministicState (f i) a := by
      apply (PMF.mem_support_pure_iff _ _).mp
      rw [← next, h]
      simp
    exact ⟨by rw [eq,fetch], h, by rw [eq,move]; rfl⟩
  refine ⟨f,op,hf,zero,last,fun i hi => ⟨(step i hi).1,(step i hi).2.1⟩,?_⟩
  intro l hl
  induction l with
  | zero => simp [zero]
  | succ l ih =>
    rw [(step l hl).2.2, ih (Nat.le_of_succ_le hl), Finset.sum_range_succ, Nat.add_assoc]

/-- A single path supplies the frame, clock, return law and resumability. -/
structure Paid (W : Window) (t : Text) (E : Finset ℕ) (P : Program) (x z : State) (k : ℕ) : Prop where
  path : Steps W t x.mem z.mem k
  pc : z.pc = x.pc + (lowered t).size
  live : z.halted = false
  spans : ∀ L, x.pc + (lowered t).size ≤ L → Span W L P x z k
  bill : DenomRAM.Billed P x z k
  prefixIn : PrefixIn t x.mem k E
  written : WritePrefix P x k E
  frame : SameOutside E x.mem z.mem

theorem place (reg : Regular t) (path : Steps W t s u k) (pre : PrefixIn t s k E)
    (hm : x.mem = s) (live : x.halted = false) (here : At P x.pc (image t x.pc)) :
    ∃ z, z.mem = u ∧ Paid W t E P x z k := by
  subst s
  obtain ⟨v, hv, pc, on, spans⟩ := path x rfl
  have host := spans P live here
  have law := (host _ le_rfl).run
  have wr := pre P x rfl live here
  exact ⟨v,hv,hv.symm ▸ path,pc,on live,host,billed reg path live here law,pre,wr,
    wr.frame k le_rfl v (by rw [law]; simp)⟩

namespace Paid

variable (h : Paid W t E P x z k)
include h

theorem law : run P k x = PMF.pure z := (h.spans _ le_rfl).run

theorem resume (fuel : ℕ) : run P (k+fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem clock : z.time ≤ x.time + W.unit (x.pc + (lowered t).size) * k :=
  (h.spans _ le_rfl).time

theorem time_le (le : j ≤ k) (hv : v ∈ (run P j x).support) : v.time ≤ z.time := by
  obtain ⟨f,op,law,_,last,_,sum⟩ := h.bill
  rw [law j le] at hv
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
  rw [← last, sum j le, sum k le_rfl]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono le)) _

theorem safe (limit : z.time ≤ x.time + T) : TapeRAM.PrefixSafe P x k T E := by
  intro i hi w hw
  have time := (h.time_le hi hw).trans limit
  have growth := TapeRAM.run_growth hw
  have bound : TapeRAM.baseline w ≤ TapeRAM.baseline x + 2*T := by omega
  exact ⟨GridRAM.live_prefix h.law h.live hi hw, h.written.frame i hi w hw, time,
    (le_max_left ..).trans bound, (le_max_right ..).trans bound⟩

end Paid

#print axioms billed
#print axioms place
#print axioms Paid.safe

end CVPRelease.CorrFuel
