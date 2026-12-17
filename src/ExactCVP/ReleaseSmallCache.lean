import ExactCVP.ReleaseSmallFinish
import ExactCVP.ReleaseTinyFrontPlaced

/-! # Exact live data at the branch after the final Gram computation -/
namespace CVPRelease.SmallCache
open LinftySVP.Algorithm (Program State WellFormed)
open CVP.Parameters (Schedule)
open FlagLayout (Bases)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open GramRebase (current cache matrix stageWidth cacheWidth)
open TinyFront (q h ybase d)
open FlagImage (Local)

variable {m n L w : ℕ} {c : Schedule} {s v u : State} {a : Bases} {H : Program}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}

def ports (a : Bases) (m n : ℕ) : TinyScan.Ports :=
  ⟨h a m n,h a m n + n*n,d a m n⟩

def width (L : ℕ) := stageWidth L + cacheWidth L

def Done (a : Bases) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (s v : State) :=
  TinyFront.Output a (current A t x n) (GramScale.rhs A t) (Twice.inputDen A t)
    (stageWidth (cvpBits A t).length) (replay A x n).basis t s.mem v.mem

theorem finish (full : LinearIndependent ℚ A.col) (data : FlagImage.resident c A t x n a s)
    (out : Done a A t x s v) (mem : u.mem = v.mem) (live : u.halted = false) (wf : WellFormed u) :
    let X := current A t x n
    let y := GramScale.rhs A t
    let D := Twice.inputDen A t
    let C := cache D X y
    let L := (cvpBits A t).length
    SmallFinish.Input L a.change (q a m n) (ybase a m n) (width L) (ports a m n)
      (replay A x n).basis t C.entries C.target D (matrix X) y (replay A x n).change u := by
  intro X y D C L
  have rep := GramRebase.at_stage t x full n
  have ind := (Greedy.replay_represents A x full n).independent
  have tiny := GramRebase.stage_small t x full n
  have shape := InputBounds.input full t
  have sizes := GramRebase.bounded rep ind (tiny.widen (UpdateRows.width_le L).2) shape.rows shape.cols
  have keep (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 245) : u.mem j = s.mem j := by
    rw [mem]; exact out.frame.same _ lo (by omega) (by omega) (by omega) (by omega) (by omega)
  have old := data.layout.transformation
  have high := data.layout.changeHigh
  have tgt := out.locations.targetEnd
  have head := out.locations.rowStart
  have last := out.locations.rowEnd
  have lim := TinyFront.f_le a m n
  have hc := out.locations.cacheHigh
  have cap := out.locations.cacheEnd
  unfold CacheRAM.cells at cap
  have bank : SmallFinish.Stored L a.change (replay A x n).change u := by
    refine ⟨(keep 240 le_rfl (by decide)).trans data.header.rank,
      (keep 242 (by decide) (by decide)).trans data.header.length,
      (keep 245 (by decide) le_rfl).trans data.header.change,high,?_⟩
    rw [mem]
    exact FlagBank.table data.coeff high old (fun j lo hi => out.frame.high _ (by omega) hi)
  refine ⟨bank,(keep 241 (by decide) (by decide)).trans data.header.rows,?_,?_,?_,?_,
    old.trans (head.trans (out.locations.rowBelow.le.trans lim)),out.locations.targetHigh,
    by omega,last.le.trans lim,⟨rep.pos,rep.entry,?_⟩,?_,?_,rep.read ind,?_,?_,?_,live,wf⟩
  · rw [mem]; exact out.scores.rowPtr
  · rw [mem]; exact out.scores.targetPtr
  · rw [mem]; exact out.scores.table
  · rw [mem]; exact out.scores.target
  · intro i; exact (GramInteger.cast_apply y i).trans (congrFun rep.vector i)
  · exact fun i j => (tiny.1 j i).trans (Nat.le_add_right ..)
  · exact fun i => (tiny.2 i).trans (Nat.le_add_right ..)
  · constructor <;> simp only [ports] <;> omega
  · rw [mem]
    exact ⟨⟨out.count,out.rhsBase,out.next,out.matrix⟩,
      out.materialized.entries,out.materialized.target⟩
  · exact ⟨fun i j => (sizes.1 i j).trans (Nat.le_add_left ..),
      fun i => (sizes.2.1 i).trans (Nat.le_add_left ..)⟩

def cost (n L cap pc : ℕ) := 1700 * (2*L+3*n+stageWidth L+cap+pc+15)^7

theorem execute {cap : ℕ} (full : LinearIndependent ℚ A.col)
    (data : FlagImage.resident c A t x n a s) (limit : a.free ≤ cap)
    (pos : 0 < n) (live : s.halted = false)
    (here : Guest.Placed H s.pc (TinyFront.program s.pc)) :
    ∃ v, Local H s v (cost n (cvpBits A t).length cap s.pc) ∧
      v.pc = s.pc+358 ∧ Done a A t x s v := by
  let L := (cvpBits A t).length
  have dim : n ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using full.fintype_card_le_finrank
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  obtain ⟨v,call⟩ := TinyFront.placed data.header data.layout
    (GramRAM.packed_iff.mpr ⟨data.columns,data.rhs⟩) data.clean pos dim
    (GramRebase.at_stage t x full n) (Greedy.replay_represents A x full n).independent
    (GramRebase.stage_small t x full n) den live here
  have price : TinyFront.fee a m n (stageWidth L) s.pc ≤ cost n L cap s.pc := by
    refine (TinyFront.fee_poly ..).trans ?_
    have hm : m ≤ L := (InputBounds.input full t).rows
    have af : a.free.size ≤ cap := (Nat.size_le.mpr Nat.lt_two_pow_self).trans limit
    have hp : s.pc.size ≤ s.pc := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold cost; gcongr
  have tick : TinyFront.ticks m n ≤ TinyFront.fee a m n (stageWidth L) s.pc :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨v,⟨⟨_,tick.trans price,call.deterministic⟩,
    call.time.trans (Nat.add_le_add_left price _),call.live⟩,call.next,call.result⟩

#print axioms finish
#print axioms execute
end CVPRelease.SmallCache
