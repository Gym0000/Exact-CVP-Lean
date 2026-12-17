import ExactCVP.ReleaseWeightFrameBoundary

/-! # Endpoint cuts, zero stride and an adjacent clean allocation -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

namespace Boundary
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

theorem zero_cut {zs : List (Coeff (l-0))} (layout : Layout a c f m l 0 zs.length)
    (input : Input a c f X y D 0 zs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (ne : 0 < zs.length) (hq : 0 < variance v) :
    Runs (WindowTable.combinedWindow f X y D 0 zs n v) text v
      (ticks m l 0 zs.length n (rawBits v)) (writes f m l 0 zs.length) (fun u =>
        u 156 = 0 ∧ u 234 = D ∧ Edge.TableAt u (base f m l) (fun i j => X j i) ∧
        WordsAt u (u 152).toNat (zs.flatMap vw) ∧
        (u 113).toNat = f + l*m + m + m*l + m + zs.length*l + 5*zs.length) := by
  apply (of_input layout input rep full (Nat.zero_le _) (fun _ => hq)).result
  intro u _ h
  have b := h.built ne
  refine ⟨h.ports.cut,b.entry.header.scale.trans ?_,?_,?_,?_⟩
  · rw [GramRebase.scale,GramCore.run,one_mul]
  · intro i j
    have off : Pick.offset 0 j = j := Fin.ext (Nat.zero_add j.val)
    exact (b.entry.matrix i j).trans (by rw [GramRebase.projected,GramCore.run,off])
  · exact (h.forest rep full (Nat.zero_le _) ne hq).2.2.1
  · rw [h.ports.free,Int.toNat_natCast,frontier_pos ne,next,WeightJoin.limit_eq,base]
    simp only [Nat.sub_zero]

/-- The IDs of zero-width records still contribute distinct weights. -/
theorem full_cut {zs : List (Coeff (l-l))} (layout : Layout a c f m l l zs.length)
    (input : Input a c f X y D l zs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (ne : 0 < zs.length) (hq : 0 < variance v) :
    let N := zs.length
    let b := WeightJoin.precision N n
    let o := base f m l + m
    Runs (WindowTable.combinedWindow f X y D l zs n v) text v
      (ticks m l l N n (rawBits v)) (writes f m l l N) (fun u =>
        u 150 = ↑N ∧ u 152 = ↑o ∧ u 151 = ↑(o+4*N) ∧ u 113 = ↑(o+5*N) ∧
        u 25 = (N : ℤ)*2^b ∧ ∀ j : Fin N,
          u (WeightJoin.weights o N+j.val) = (2 : ℤ)^b ∧
          u ((u 151).toNat+j.val) = ((j.val+1 : ℕ) : ℤ)*2^b) := by
  intro N b o
  apply (of_input layout input rep full le_rfl (fun _ => hq)).result
  intro u _ h
  have same (i j : Fin zs.length) : zs.get i = zs.get j := by
    funext e
    have := e.isLt
    omega
  obtain ⟨cells,mass⟩ := ScaledWeights.Boundary.tied (h.built ne) hq
    (fun i j => by rw [same i j])
  have row : rowBase (base f m l) m (l-l) = o := by simp [rowBase,WeightJoin.targetBase,o]
  have sc : scoreBase (base f m l) m (l-l) zs.length = o := by
    rw [scoreBase,row]
    simp
  have cs : sums o N = o+4*N := by unfold sums WeightJoin.weights WeightJoin.pairs; omega
  refine ⟨h.ports.count,?_,?_,?_,mass,?_⟩
  · rw [h.ports.table,records,ite_eq_right ne.ne',row]
  · rw [h.ports.cumulative,sumBase,ite_eq_right ne.ne',next,sc]; exact congrArg Nat.cast cs
  · rw [h.ports.free,frontier_pos ne,next,sc,limit]
    exact congrArg Nat.cast (show sums o N + N = o + 5*N by omega)
  · rw [h.ports.cumulative,Int.toNat_natCast,sumBase,ite_eq_right ne.ne',next,sc]
    rw [sc] at cells
    exact cells

section Singleton
open LinftySVP.Algorithm (init)
open ScaledWeights.Boundary (X y after rank rep)
open WindowTable.Boundary (resident)

def one : List (Coeff (15*0+2-2)) := [fun _ => 0]

/-- The target ends at 286. Both the free cursor and the empty child
array start there. No padding separates input and output storage. -/
noncomputable def tight (v : Memory) : Memory :=
  let a := (((resident v).update 210 2).update 211 286).update 212 280
  let b := (((a.update 216 2).update 217 2).update 233 1).update 243 4
  (((b.update 244 286).update 245 1).update 56 6).update 57 6

theorem tight_input (v : Memory) :
    Input 280 286 286 ScaledWeights.Boundary.X ScaledWeights.Boundary.y 4 2 one 1 (tight v) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [tight,Finsupp.update_apply,one]
  · have packed := WindowTable.Boundary.packed v
    intro j hj i
    have lo : 280 ≤ 280+j*2+i.val := by omega
    have hi : 280+j*2+i.val ≤ 285 := by omega
    refine Eq.trans ?_ (packed j hj i)
    generalize 280+j*2+i.val = b at lo hi ⊢
    interval_cases b <;>
      simp [tight,WindowTable.Boundary.start,WindowTable.Boundary.dirty,Finsupp.update_apply]
  · intro _ i
    have := i.isLt
    omega

private theorem update_below {v : Memory} {i : ℕ} {z : ℤ} (lo : i < 286)
    (old : Guest.Clean 286 v) : Guest.Clean 286 (v.update i z) := by
  intro d hd
  simp [Finsupp.update_apply, show d ≠ i by omega, old d hd]

theorem tight_tail {v : Memory} (hv : Guest.Clean 286 v) : Guest.Clean 286 (tight v) := by
  unfold tight resident
  repeat apply update_below (by decide)
  exact hv

/-- The positive singleton ends exactly one word past its total, including
the full projected target even though there are no suffix coordinates. -/
theorem singleton {v : Memory} (hv : Guest.Clean 286 v) :
    let s : State := {init (tight v) with pc := 1}
    ∃ z j, run host j s = PMF.pure z ∧ z.pc = 467 ∧ z.halted = false ∧
      z.mem 150 = 1 ∧ z.mem 151 = 298 ∧ z.mem 152 = 294 ∧ z.mem 156 = 2 ∧
      z.mem 113 = 299 ∧ z.mem 297 = 32 ∧ z.mem 298 = 32 ∧ z.mem 25 = 32 ∧
      Guest.Clean 299 z.mem ∧ ¬ Guest.Clean 298 z.mem ∧
      (∀ i ≤ j, ∀ b ∈ (run host i s).support, b.mem 285 = 4 ∧ Guest.Clean 299 b.mem) := by
  intro s
  have lay : Layout 280 286 286 2 (15*0+2) 2 one.length := ⟨by decide,by decide,by decide,by decide⟩
  have hq : 0 < variance s.mem := by
    change 0 < variance (tight v)
    norm_num [variance,tight,Finsupp.update_apply]
  have ne : 0 < one.length := by decide
  obtain ⟨z,j,out,hosts⟩ := placed (s := s) lay (tight_input v) rep rank (by decide)
    (fun _ => hq) rfl
  have x := hosts host code
  have p := out.ports
  obtain ⟨cells,mass⟩ := ScaledWeights.Boundary.tied (out.built ne) hq
    (fun i j => by rw [show i = j from Subsingleton.elim (α := Fin 1) i j])
  obtain ⟨weight,sum⟩ := cells ⟨0,ne⟩
  have edge : z.mem 298 = 32 := sum.trans (by change (1 : ℤ)*2^(5 : ℕ) = 32; decide)
  have fresh : Guest.Clean 286 s.mem := tight_tail hv
  refine ⟨z,j,x.paid.returned,x.paid.pc,x.paid.live,p.count,p.cumulative,p.table,p.cut,p.free,
    weight.trans (by decide),edge,mass.trans (by decide),x.frame.clean fresh,?_,?_⟩
  · intro wrong
    have h := wrong 298 le_rfl
    omega
  · intro i hi b hb
    have fr := (x.during hi hb).1
    refine ⟨(fr.prior 285 (by decide) (by decide)).trans ?_,fr.clean fresh⟩
    change tight v 285 = 4
    simp [tight,resident,Finsupp.update_apply]

end Singleton

#print axioms zero_cut
#print axioms full_cut
#print axioms tight_input
#print axioms singleton

end Boundary
end CVPRelease.WeightFrame
