import ExactCVP.ReleaseGroupWinnerCost

/-! # Live continuation at every placement and standalone execution -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State run run_add run_one step_halt)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Spec (Basis)
open ScoreFold (Row Reply)

variable {m n w F L p q j i v g k : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ}
  {old : Reply n} {z : Row n} {P : Program} {s b : State} {l : Edge.Log}

/-- Physical certificate, including the exact dynamic count and the
logarithmic price of each tick. The caller may continue at PC + 65. -/
structure Paid (c : Schedule) (F L w m n v g : ℕ) (P : Program) (s b : State)
    (k : ℕ) (l : Edge.Log) : Prop where
  run_eq : run P k s = PMF.pure b
  next : b.pc = s.pc + 65
  live : b.halted = false
  count : k ≤ m * (10*n + 17) + 32
  words : PrefixBounds P s k F (wordBound c F L w m n v g)
  time : b.time ≤ s.time + price c F L w m n v g * k
  writePrefix : WritePrefix P s k writes
  length : l.length = k
  follows : Chunks.Follows P s l
  noStore : ScoreFold.NoStore P s k

namespace Paid

variable (h : Paid c F L w m n v g P s b k l)
include h

theorem frame_at {a : ℕ} {u : State} (le : a ≤ k) (mem : u ∈ (run P a s).support) :
    SameOutside writes s.mem u.mem := h.writePrefix.frame a le u mem

theorem frame : SameOutside writes s.mem b.mem :=
  h.frame_at le_rfl (by rw [h.run_eq, PMF.mem_support_pure_iff])

theorem bill : b.time ≤ s.time + fee c F L w m n v g :=
  h.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.count) _)

theorem asLocal : FlagImage.Local P s b (fee c F L w m n v g) := by
  have pos : 0 < price c F L w m n v g := by unfold price; omega
  have enough := (Nat.le_mul_of_pos_left k pos).trans (Nat.mul_le_mul_left _ h.count)
  exact ⟨⟨k,enough,h.run_eq⟩,h.bill,h.live⟩

theorem resume (a : ℕ) : run P (k+a) s = run P a b := by
  rw [run_add, h.run_eq, PMF.pure_bind]

end Paid

theorem placed (h : Args c F w p q v j i B t z s.mem) (inc : Incumbent F w B t old s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) (limit : s.pc + 65 ≤ L) :
    ∃ b, Paid c F L w m n v (j+i+1) P s b (ticks m old z) (accesses p q B t old z) ∧
      Post c F w p q v j i B t old z s.mem b.mem := by
  obtain ⟨u,tr,post⟩ := path h inc
  obtain ⟨b,pc,running,result,span,time,wr,_⟩ := tr.toExactRun.placed
    (post := Post c F w p q v j i B t old z s.mem) post P s rfl live here L limit
  have follows := tr.accesses P s rfl live here
  rw [unit_price] at time
  refine ⟨b,⟨span.run,pc,running,ticks_le m old z,?_,time,wr,tr.length,follows,?_⟩,result⟩
  · rw [← env_width]
    exact span.prefix
  · rw [← tr.length]
    exact ScoreFold.no_store follows (no_stores ..)

/-- At a single site the exact return address suffices as the code limit. -/
theorem placed_here (h : Args c F w p q v j i B t z s.mem) (inc : Incumbent F w B t old s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) :
    ∃ b, Paid c F (s.pc+65) w m n v (j+i+1) P s b (ticks m old z) (accesses p q B t old z) ∧
      Post c F w p q v j i B t old z s.mem b.mem :=
  placed h inc live here le_rfl

/-- The closed image has a live breakpoint at 65. Exactly one additional
tick halts with that same memory at an extra cost of one. -/
theorem closed (h : Args c F w p q v j i B t z s.mem) (inc : Incumbent F w B t old s.mem)
    (live : s.halted = false) (start : s.pc = 0) :
    ∃ b, Paid c F 65 w m n v (j+i+1) program s b (ticks m old z) (accesses p q B t old z) ∧
      Post c F w p q v j i B t old z s.mem b.mem ∧ b.pc = 65 ∧
      run program (ticks m old z + 1) s = PMF.pure (b.advance 1 b.pc b.mem true) ∧
      (b.advance 1 b.pc b.mem true).time ≤ s.time + fee c F 65 w m n v (j+i+1) + 1 := by
  have here : At program s.pc (code s.pc) := by rw [start]; exact program_at
  obtain ⟨b,exec,post⟩ := placed (L := 65) h inc live here (by omega)
  have pc : b.pc = 65 := by rw [exec.next,start]
  refine ⟨b,exec,post,pc,?_,Nat.add_le_add_right exec.bill 1⟩
  rw [exec.resume, run_one]
  exact step_halt _ _ exec.live (by rw [pc]; exact program_halt)

#print axioms Paid.frame_at
#print axioms Paid.frame
#print axioms Paid.bill
#print axioms Paid.asLocal
#print axioms Paid.resume
#print axioms placed
#print axioms placed_here
#print axioms closed

end CVPRelease.GroupWinner
