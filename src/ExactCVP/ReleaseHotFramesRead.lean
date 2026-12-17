import ExactCVP.ReleaseHotFramesPair

/-! # Readback, high-memory frame and measured space -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open LinftySVP.Algorithm (space WellFormed)

/-- Read the two tables in call order, using their final register pairs. -/
def read (n : ℕ) (v : Memory) : Pair n :=
  (MoveStream.read v n (leftBase v) (v 157).toNat,
    MoveStream.read v n (base v) (v 41).toNat)

def shiftView (n : ℕ) (v : Memory) : Coeff n := Edge.rowView v (v 158).toNat n

/-- Endpoint footprint. The guests may also write outside this set before returning. -/
def changed (F G : ℕ) := (Finset.range 265).erase 257 ∪ Finset.Ico F G

variable {m n F G H q w B C : ℕ} {tag : Coeff n} {P : Program} {s : State} {L R : Slot}
    {p r : PMF (Rows n)} {ρ : PMF (Exit (Pair n))}
    {xs ys : Rows n} {u v : Memory}

theorem read_table {o : ℕ} (h : Edge.TableAt v o xs.get) :
    MoveStream.read v n o xs.length = xs := by
  apply List.ext_getElem (MoveStream.read_length ..)
  intro i _ hi
  rw [MoveStream.read_get _ _ _ _ _ hi]
  exact funext (h ⟨i,hi⟩)

theorem Output.read (h : Output m F G H q tag u xs ys v) :
    HotFrames.read n v = (xs,ys) := by
  rw [HotFrames.read, h.first.count, h.second.count, Int.toNat_natCast, Int.toNat_natCast,
    read_table h.first.data, read_table h.second.rows]

theorem Output.shift (h : Output m F G H q tag u xs ys v) : shiftView n v = tag := by
  rw [shiftView, h.stock.shift, Int.toNat_natCast]
  exact funext h.stock.data

/-- Both stack frames remain allocated even if both lists are empty. -/
theorem Output.order (h : Output m F G H q tag u xs ys v) :
    q + n ≤ F ∧ F + 18 ≤ leftBase v ∧ leftBase v + xs.length*n ≤ G ∧
    G + 8 ≤ base v ∧ base v + ys.length*n ≤ free v ∧ free v ≤ H ∧
    F + 26 + xs.length*n + ys.length*n ≤ free v := by
  have l := h.first.low
  have r := h.second.low
  have a := h.first.room
  have b := h.second.room
  exact ⟨h.stock.room, l, a, r, b, h.second.bound, by omega⟩

theorem Output.frame (h : Output m F G H q tag u xs ys v) (old : Guest.Clean F u) :
    SameOutside (changed F (free v)) u v := by
  intro i hi
  simp only [changed, Finset.mem_union, Finset.mem_erase, Finset.mem_range,
    Finset.mem_Ico] at hi
  by_cases link : i = 257
  · subst i; exact h.anchor
  by_cases lt : i < F
  · exact h.stock.prior i (by omega) lt
  · exact (h.clean.clean i (by omega)).trans (old i (by omega)).symm

namespace Execution

variable (path : Execution L R P s m F H q w B C tag p r ρ)
include path

theorem read_law : ρ.map (fun e => read n e.state.mem) = ordered p r := by
  rw [← path.stage.law]
  apply Repeat.map_on
  intro e he
  obtain ⟨_, out⟩ := (path.stage.post e he).1.result
  exact out.read

theorem joint : ρ.map (fun e => (shiftView n e.state.mem, read n e.state.mem)) =
    (ordered p r).map (Prod.mk tag) := by
  rw [← path.stage.law, PMF.map_comp]
  apply Repeat.map_on
  intro e he
  obtain ⟨_, out⟩ := (path.stage.post e he).1.result
  rw [out.shift, out.read]
  rfl

theorem resume (N : ℕ) (enough : B + C + cost H w 185 ≤ N) :
    run P N s = ρ.bind fun e => run P (N-e.ticks) e.state :=
  path.stage.segment.resume N (by rw [total_eq]; exact enough)

/-- This bound also works with a stale initial peak. -/
theorem resources (e : Exit (Pair n)) (he : e ∈ ρ.support) :
    e.state ∈ (run P e.ticks s).support ∧ e.ticks ≤ B+C+185 ∧
    e.state.time ≤ s.time + (B+C+cost H w 185) ∧
    e.state.peak ≤ TapeRAM.baseline s + 2*(e.state.time - s.time) ∧
    space e.state.mem ≤ TapeRAM.baseline s + 2*(e.state.time - s.time) := by
  have seen := path.stage.segment.physical e he
  have time := (path.stage.post e he).2
  rw [total_eq] at time
  have growth := TapeRAM.run_growth seen
  unfold TapeRAM.baseline at growth ⊢
  refine ⟨seen, ?_, time, by omega, by omega⟩
  obtain ⟨a, μ, ν, next, l, rights, rfl⟩ := path.paths
  obtain ⟨x, hx, y, hy, rfl⟩ := pairs_support he
  obtain ⟨_, _, ri⟩ := rights x hx
  obtain ⟨z, hz, _, tx, _⟩ := l.trace x hx
  obtain ⟨t, ht, _, ty, _⟩ := ri.trace y hy
  have := l.inner.segment.bounded z hz
  have := ri.inner.segment.bounded t ht
  obtain ⟨i,j,k,d⟩ := lengths
  change x.ticks + y.ticks ≤ _
  omega

theorem space_bound (formed : WellFormed s) (e : Exit (Pair n)) (he : e ∈ ρ.support) :
    e.state.peak ≤ s.peak + 2 * (B+C+cost H w 185) ∧
    space e.state.mem ≤ s.peak + 2 * (B+C+cost H w 185) := by
  obtain ⟨_, _, h, pe, sp⟩ := path.resources e he
  rw [TapeRAM.baseline_eq formed] at pe sp
  omega

end Execution

#print axioms read
#print axioms Output.read
#print axioms Output.frame
#print axioms Output.order
#print axioms Execution.read_law
#print axioms Execution.joint
#print axioms Execution.resources
#print axioms Execution.space_bound

end CVPRelease.HotFrames
