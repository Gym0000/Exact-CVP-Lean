import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseAuxRows

/-!
# Shared rational rows for an ascending auxiliary frame

A zero-row shear is the identity at every exponent. The two new
instructions supply zero as the exponent counter for this one conversion.
The forest still computes its true routing depth from the original rank
and the index on the traversal record.
-/
namespace CVPRelease.AuxChart
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open GramCore (Column Data)
open GramRebase (Represents cache)
open ForestArgs (emitArgs)
open LayerTables (plan Context Finished)
open FlagImage (Local)
open PickScan (Fraction)
open scoped RSA.Machine.Primitives

abbrev rank (l : ℕ) := 15*0+l
def zero : List Transfers.Link := [(r[102],r[20])]
def program (pc : ℕ) := Transfers.program zero pc ++ AuxRows.image (pc+2)

theorem length (pc : ℕ) : (program pc).length = 223 := by
  rw [program,List.length_append,Transfers.length,AuxRows.image_length];rfl

variable {m n l k i F G : ℕ} {p : Fraction} {s z v : State} {P : Program}
  {X : Data m (rank l)} {y : Column m} {D : ℤ}
  {A : Basis m (rank l)} {t : Fin m → ℚ} {Q : ℚ}
  {xs : List (Coeff (rank l-k))}
  {h : Context (emitArgs n l i F) p G xs.length m k}

def cost (X : Data m (rank l)) (y : Column m) (D : ℤ) (hk : k ≤ rank l) (f pc : ℕ) :=
  Transfers.price zero 0 +
    AuxRows.polynomial (rank l) k 1 (CacheLeaf.rowBits (cache D X y) hk) f.size (pc+2).size

structure Done (A : Basis m (rank l)) (t : Fin m → ℚ) (hk : k ≤ rank l)
    (f : ℕ) (v z : State) : Prop where
  chart : AuxRows.Table A t hk f z.mem
  earlier : ∀ a, 257 ≤ a → a < f → z.mem a = v.mem a
  bank : ∀ a, 140 ≤ a → a < 200 → a ≠ 155 → z.mem a = v.mem a
  clean : Guest.Clean (AuxRows.next (rank l) k f) z.mem

theorem execute (out : Finished (emitArgs n l i F) X y D k G xs p Q h s v)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (live : v.halted = false) (site : Guest.Placed P v.pc (program v.pc)) :
    let a := plan (emitArgs n l i F) p G xs.length m k h
    ∃ z, Local P v z (cost X y D a.hk a.next v.pc) ∧ z.pc = v.pc+223 ∧
      Done A t a.hk a.next v z := by
  intro a
  have good : Transfers.valid zero := by simp [Transfers.valid,Transfers.dest,Transfers.src,zero]
  have small : Transfers.bounded zero 0 v.mem := by
    simp only [Transfers.bounded,zero,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    exact le_refl 0
  unfold program at site
  obtain ⟨u,r,mv,copy⟩ := Transfers.execute good small live (Compile.placed_left site)
  have pc : u.pc = v.pc+2 := r.next
  have stable (j : ℕ) (lo : 103 ≤ j) : u.mem j = v.mem j :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,zero];omega)
  have low := a.front
  have room : a.F + k*rank l+k ≤ a.next := by
    rw [ChartPack.Plan.next_eq]
    change _ ≤ a.F+k*rank l+4*k
    omega
  have input : AuxRows.Input (cache D X y) a.hk 0 a.F a.next u.mem := by
    have kept := out.chart.toCopied
    obtain ⟨w,old,older,_⟩ := out.source
    have stamp : u.mem 102 = 0 := copy (r[102],r[20]) (by decide)
    refine ⟨⟨low,room,?_,?_⟩,stamp,(stable _ (by decide)).trans out.chart.next,
      (stable _ (by decide)).trans ((older _ (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans old.result.ports.rank),(stable _ (by decide)).trans out.chart.base,
      (stable _ (by decide)).trans ((older _ (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans old.result.ports.cut)⟩
    · intro i
      exact (stable _ (by omega)).trans (kept.lines i)
    · intro i
      exact (stable _ (by omega)).trans (kept.targets i)
  have more := Compile.placed_right site
  rw [show (Transfers.program zero v.pc).length = 2 from (Transfers.length ..).trans rfl,
    ← pc] at more
  obtain ⟨z,steps,e,table,_,whereAt,_,_,run,_⟩ :=
    AuxRows.shared_placed rep full input mv.live more
  have frame := e.result.frame
  have clean : Guest.Clean a.next u.mem := fun j hi =>
    (stable _ (by have := a.front_le;omega)).trans (out.clean _ hi)
  rw [pc] at run whereAt
  exact ⟨z,mv.join run,whereAt,table,
    fun j hi lt => (frame.old _ hi lt).trans (stable _ (by omega)),
    fun j hi lt other => (frame.regs _ (by omega) (by omega) (by omega) other).trans
      (stable _ (by omega)),e.result.clean clean⟩

#print axioms program
#print axioms length
#print axioms execute
end CVPRelease.AuxChart
