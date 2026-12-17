import ExactCVP.ReleaseMoveStreamLaw

/-! # The usable live exit, precise caller frame and common price -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open LinftySVP.Algorithm (space)
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}

/-- Use the *actual* consumed length in the write frame at return. -/
def changes (P b o n k words : ℕ) :=
  rg 0 258 ∪ {b-1} ∪ rg o (k*n) ∪ rg P words

theorem cap_size (P k h : ℕ) (A : Basis m n) :
    (cap P k h A).size ≤ P.size + k.size + 3*n.size + 2*m.size + h.size +
      5*(SvcRate.queryWidth ((Spec.svpBits A).length + h)).size + 37 := by
  have inc := MoveOne.limit_size 0 h A
  rw [MoveOne.limit_eq,Nat.zero_add,show (0:ℕ).size = 0 from rfl] at inc
  have := IssuedClip.product_size k (MoveOne.increment h A)
  have := ClipRAM.sum_width P (k*MoveOne.increment h A)
  unfold cap
  apply ClipRAM.max_width <;> omega

/-- All the return guarantees concern the same element of the joint exit law. -/
structure Result (H S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n) (e : ℤ)
    (P b o h u k : ℕ) (s : State) (z : Exit (List (Label m n h))) : Prop where
  length : z.value.length = k
  ticks : z.ticks ≤ budget S τ A X e P h u k s.pc
  member : z.state ∈ (run H z.ticks s).support
  pc : z.state.pc = s.pc + (code s.pc S).length
  live : z.state.halted = false
  well : WellFormed z.state
  time : z.state.time ≤ s.time + budget S τ A X e P h u k s.pc
  peak : z.state.peak ≤ s.peak + 2 * budget S τ A X e P h u k s.pc
  stored : Stored A X e P b o h u k s z
  frame : SameOutside (changes P b o n k (used z.value)) s.mem z.state.mem

namespace Run

variable (g : Run H S τ A X e P b o h u k s μ)
include g

theorem finish (hz : z ∈ μ.support) :
    z.value.length = k ∧ z.state.pc = s.pc + (code s.pc S).length ∧
    z.state.halted = false ∧ WellFormed z.state ∧
    z.state.time ≤ s.time + budget S τ A X e P h u k s.pc := by
  obtain ⟨v,init,pos,p,y,path,rfl⟩ := g.visit hz
  have ready := start_ready (S := S) g.entry g.well init pos p
  have final := path.at_end (by
    simp only [body,List.length_replicate]
    exact ready)
  change Ready S A X e b h u (cap P k h A) (s.pc+3) 0 y.state at final
  obtain ⟨stop,live,well,_⟩ := final
  simp only [nextPC,lt_self_iff_false,ite_false,end_eq] at stop
  have startTime := init.time
  rw [pos] at startTime
  change v.time ≤ s.time + initFee (cap P k h A) s.pc at startTime
  have bound := path.bound
  simp only [List.length_replicate,body] at bound
  refine ⟨bound.1,stop,live,well,?_⟩
  change y.state.time ≤ _
  rw [budget,← Nat.add_assoc]
  exact bound.2.2.trans (Nat.add_le_add_right startTime _)

theorem result (hz : z ∈ μ.support) : Result H S τ A X e P b o h u k s z := by
  obtain ⟨len,pc,live,wf,time⟩ := g.finish hz
  have st := g.stored hz
  have member := g.segment.physical _ hz
  have pk := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s _ g.well member
  refine ⟨len,g.segment.bounded _ hz,member,pc,live,wf,time,by omega,st,?_⟩
  intro i away
  simp only [changes,Finset.mem_union,Finset.mem_singleton,mem_rg] at away
  by_cases lt : i < P
  · exact st.kept i (by omega) lt (by omega) (by rw [mem_rg]; omega)
  · exact (st.ports.free i (by omega)).trans (g.entry.one.free i (by omega)).symm

/-- Output word indexing is chronological from the original base, with
no compression of repeated or failed calls. -/
theorem rowAt (hz : z ∈ μ.support) (i : ℕ) (hi : i < k) :
    Edge.RowAt z.state.mem (o+i*n) (row (z.value[i]'(by rw [(g.result hz).length]; exact hi))) := by
  have eq := read_get z.state.mem n o k i hi
  simp only [(g.stored hz).rows,List.getElem_map] at eq
  exact congrFun eq.symm

theorem exit (hz : z ∈ μ.support) :
    z.state.mem (b-1) = 0 ∧ z.state.mem 104 = ((o+k*n : ℕ) : ℤ) ∧
    z.state.mem 212 = ((P+used z.value : ℕ) : ℤ) ∧
    P < P+used z.value ∧ P+used z.value ≤ P + k * MoveOne.increment h A ∧
    Guest.Clean (P+used z.value) z.state.mem ∧
    Edge.TableAt z.state.mem b X ∧ Kept P b o n k s.mem z.state.mem := by
  have out := g.stored hz
  have lt := Nat.mul_pos g.entry.positive (by omega : 0 < NetTape.length n h + 2)
  exact ⟨out.ports.count,out.ports.caller.output,out.ports.first.base,
    Nat.lt_add_of_pos_right (lt.trans_le out.lower),Nat.add_le_add_left out.upper _,
    out.ports.free,out.ports.left,out.kept⟩

/-- Both measures are bounded by the same count times a uniform
single-call price. The one-off setup is also included in this looser bound. -/
theorem charge (hz : z ∈ μ.support) :
    let D := cap P k h A
    let B := k * (initFee D s.pc + allowance S τ A X e h u D (s.pc+3))
    z.ticks ≤ B ∧ z.state.time ≤ s.time+B ∧ z.state.peak ≤ s.peak+2*B ∧
      space z.state.mem ≤ s.peak+2*B := by
  intro D B
  have r := g.result hz
  have le : budget S τ A X e P h u k s.pc ≤ B := linear g.entry.positive
  have pk := r.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _)
  have wf : space z.state.mem ≤ z.state.peak := r.well
  exact ⟨r.ticks.trans le,r.time.trans (Nat.add_le_add_left le _),pk,wf.trans pk⟩

end Run
end CVPRelease.MoveStream
