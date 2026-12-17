import ExactCVP.ReleaseAuxEntryPath

/-! # The library path of the 758-instruction table builder

The windows of the scale, transfer, weight and chart routines may differ.
The composed path uses their maxima. Pricing uses the original local bounds.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open EndLeaf (short_at)
open LayerTables (Context plan Finished)
open LayerScale (Feed)

def prepareWrites := LayerScale.writes ∪ Transfers.touched LayerScale.load
def weightWrites (f m l k N : ℕ) := prepareWrites ∪ WeightFrame.writes f m l k N
def chartWrites {d r k : ℕ} (a : ChartPack.Plan d r k) :=
  Transfers.touched LayerTables.wire ∪ ChartPack.writes a
def tablesWrites {d r k : ℕ} (a : ChartPack.Plan d r k) (f m N : ℕ) :=
  weightWrites f m (15*d+r) k N ∪ chartWrites a

variable {m k G g ch : ℕ} {x : Args} {p : Fraction} {Q : ℚ}
    {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

theorem scale_path (h : Feed x X y D g ch k xs p s) :
    ∃ v, Path prepareText s v prepareWrites ∧ LayerScale.Prepared x X y D g ch k xs p s v := by
  obtain ⟨_,steps,_,fr,pre⟩ := LayerScale.exact_run h.valid h.input h.num h.den
  obtain ⟨a,_,first⟩ := PickRow.returning h.live steps fr pre
  have ok : Transfers.valid LayerScale.load := by
    simp [LayerScale.load,Transfers.valid,Transfers.dest,Transfers.src]
  obtain ⟨u,latter⟩ := transfer_path ok first.live
  have path : Path prepareText s u prepareWrites :=
    Path.seq (a:=LayerScale.text) (s:=s) (u:=a) ⟨_,_,first⟩ latter
  obtain ⟨v,localRun,pc,ready⟩ := LayerScale.prepare h (short_at _ _)
  rw [← LayerScale.pre_length s.pc] at pc
  have eq := path.identify localRun pc (prepare_image _)
  exact ⟨v,eq ▸ path,ready⟩

theorem weight_path (h : Feed x X y D g ch k xs p s)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    ∃ v, Path weightText s v (weightWrites x.f m (15*x.d+x.tail) k xs.length) ∧
      LayerWeight.Stored x X y D k xs p Q s v := by
  obtain ⟨u,pre,ready⟩ := scale_path h
  obtain ⟨level,positive,_⟩ := LayerWeight.level ready.value pos eq
  obtain ⟨v,j,_,hosts⟩ := WeightFrame.placed h.layout ready.weight rep full h.cut
    (fun _ => positive) pre.live
  have call := hosts _ (short_at _ _)
  exact ⟨v,pre.seq ⟨_,j,call.paid.toReturn⟩,LayerWeight.store ready call level⟩

theorem chart_path (h : Context x p G xs.length m k)
    (res : LayerWeight.Stored x X y D k xs p Q s v)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (live : v.halted = false) :
    ∃ z, Path chartText v z (chartWrites (plan x p G xs.length m k h)) := by
  have ok : Transfers.valid LayerTables.wire := by
    simp [LayerTables.wire,Transfers.valid,Transfers.dest,Transfers.src]
  obtain ⟨u,copy⟩ := transfer_path ok live
  obtain ⟨w,localRun,pc,_,chart⟩ := LayerTables.load h res addr cells live (short_at _ _)
  rw [← LayerTables.wire_length v.pc] at pc
  have eq := copy.identify localRun pc rfl
  subst u
  obtain ⟨z,j,e⟩ := ChartPack.placed chart localRun.live (short_at _ _)
  exact ⟨z,copy.seq ⟨_,j,e.paid.toReturn⟩⟩

def tablesPrice (x : Args) (p : Fraction) (X : Data m (15*x.d+x.tail))
    (y : Column m) (D : ℤ) (g ch k G : ℕ) (xs : List (Coeff (15*x.d+x.tail-k)))
    (h : Context x p G xs.length m k) (pc : ℕ) :=
  LayerWeight.cost x X y D g ch k xs p pc +
    LayerTables.charge (plan x p G xs.length m k h) (cache D X y) (pc+523)

/-- Recover the complete write trace while retaining the real cost and
the dependent postcondition of LayerTables.execute on the same state. -/
theorem tables (h : Context x p G xs.length m k) (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    let a := plan x p G xs.length m k h
    ∃ z, Paid tablesText s z (tablesWrites a x.f m xs.length)
      (tablesPrice x p X y D g ch k G xs h s.pc) ∧ Finished x X y D k G xs p Q h s z := by
  intro a
  obtain ⟨v,pre,stored⟩ := weight_path entry rep full pos eq
  obtain ⟨w,post⟩ := chart_path h stored addr cells pre.live
  have path := pre.seq post
  obtain ⟨z,localRun,pc,out⟩ := LayerTables.execute h entry addr cells rep full pos eq (short_at _ _)
  rw [← LayerTables.length s.pc] at pc
  have same := path.identify localRun pc (tables_image _)
  subst w
  exact ⟨z,⟨path,localRun.time⟩,out⟩

#print axioms prepareWrites
#print axioms tablesWrites
#print axioms scale_path
#print axioms weight_path
#print axioms chart_path
#print axioms tables

end CVPRelease.AuxEntry
