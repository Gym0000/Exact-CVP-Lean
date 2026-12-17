import ExactCVP.ReleaseAuxWrapped
import ExactCVP.ReleaseRiseLoop

/-! # Reconstruct a typed emission job from the actual popped records -/
namespace CVPRelease.AuxRequest
open LinftySVP.Algorithm (State Memory Program)
open RiseLoop (Request Input Start free base)
open AuxEntry (Job Valid)
open GramCore (Data Column)
open FlagImage (Stage)
open SpineLaw (Table Rows read erase)
open Spec (Coeff)

variable {m n i unit : ℕ} {x : Input m n} {P : Program} {entry s v z : State}
    {xs : Table} {hi : i+1 < x.frames.length}
    {X : Data m n} {y : Column m}

/-- High packed integers belong to the original call. They survive the
entire descent and every subsequent allocation. -/
structure Original (x : Input m n) (X : Data m n) (y : Column m) (entry : State) : Prop where
  start : Start x entry
  rep : GramRebase.Represents X y x.D x.A x.t
  full : LinearIndependent ℚ x.A.col
  packed : GramRAM.Packed entry.mem x.columns X y
  layout : LayerCache.Layout x.columns x.firstFree m n

noncomputable def job (x : Input m n) (X : Data m n) (y : Column m)
    (i : ℕ) (hi : i+1 < x.frames.length) (xs : Table) (s : State) :=
  AuxEntry.ofRise X y x.D x.A x.t x.columns (free s.mem+9) (base s.mem)
    x.seed x.frames i hi (read x.frames[i+1].remaining xs)

variable (orig : Original x X y entry) (req : Request x P entry unit i hi xs s)
    (height : 265 ≤ base s.mem)

include orig req height in
theorem facts :
    Valid (job x X y i hi xs s) ∧ AuxEntry.Record (job x X y i hi xs s) s.mem := by
  have front := req.bank.floor
  have old := orig.layout
  have layout : LayerCache.Layout x.columns (free s.mem+9) m n :=
    ⟨old.high,old.stop.trans (front.trans (Nat.le_add_right ..))⟩
  have stop := (req.bank.table.typed req.width).2
  have room : base s.mem + (read x.frames[i+1].remaining xs).length*x.frames[i+1].remaining ≤
      free s.mem+9 := by rw [SpineLaw.read,List.length_map];exact stop.trans (Nat.le_add_right ..)
  obtain ⟨ok,r,_⟩ := AuxEntry.from_record orig.rep orig.full orig.start.schedule req.current
    (read x.frames[i+1].remaining xs) layout height room
  exact ⟨ok,r⟩

include orig req in
theorem start : RiseFrame.Input (free s.mem) s.mem :=
  ⟨orig.layout.front.trans req.bank.floor,req.bank.cursor,req.bank.clean⟩

include orig req height in
theorem input (call : RiseFrame.Call (free s.mem) s.mem v.mem) (live : v.halted = false) :
    AuxEntry.Input (job x X y i hi xs s) v := by
  have r := (facts orig req height).2
  have ord := req.bank.metadata
  have tab := req.bank.table
  have ptr := tab.typed req.width
  have rows := (PeelRAM.words_iff ..).mp ptr.1
  have packed : GramRAM.Packed v.mem x.columns X y := by
    intro l hl a
    have := orig.layout.high
    have room := orig.layout.stop
    rw [Nat.succ_mul] at room
    have := Nat.mul_le_mul_right m hl
    have := req.bank.floor
    exact (call.prior _ (by omega) (by omega)).trans
      ((req.bank.prior _ (by omega) (by omega)).trans (orig.packed l hl a))
  refine ⟨⟨(call.ports _ (by decide)).trans ord.ambient,(call.ports _ (by decide)).trans ord.rank,
    (call.ports _ (by decide)).trans ord.columns,(call.ports _ (by decide)).trans ord.denominator,
    call.free,(call.ports _ (by decide)).trans tab.addr,?_,packed,?_⟩,
    r.keep (fun a lo lt => call.ports a (by omega)),call.clean,live⟩
  · exact (call.ports _ (by decide)).trans (tab.count.trans
      (congrArg Nat.cast (List.length_map _).symm))
  · intro a b
    have edge := Edge.flat_bound a b
    have bound : base s.mem + (job x X y i hi xs s).xs.length *
        (job x X y i hi xs s).cur.remaining ≤ free s.mem := by
      change base s.mem + (read x.frames[i+1].remaining xs).length*x.frames[i+1].remaining ≤ _
      rw [SpineLaw.read,List.length_map];exact ptr.2
    change v.mem (base s.mem+a.val*(job x X y i hi xs s).cur.remaining+b.val) = _
    exact (call.prior _ (by omega) (by omega)).trans (rows a b)

include req in
theorem equation :
    let j := job x X y i hi xs s
    (SpineLaw.recorded RecPlan.fair x.A x.t (SpineLaw.confidence n) j.parent j.cur
      (erase j.xs)).map erase = x.emit i hi xs := by
  intro j
  have e : erase j.xs = xs := SpineLaw.erase_read req.width
  rw [e]
  exact (PMF.monad_map_eq_map ..).symm

#print axioms facts
#print axioms start
#print axioms input
#print axioms equation
end CVPRelease.AuxRequest
