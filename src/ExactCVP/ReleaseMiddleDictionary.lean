import ExactCVP.ReleaseMiddlePlaced

/-!
# From physical triples to the keyed stream

The resident home array can be any exact assignment on the given stream.
In particular, a Slots.Partition certificate suffices even when the sorted
IDs were supplied in a different tie order. Payloads need no equality test.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

variable {κ α : Type*} {src dst : ℕ} {f h : Fin u → ℕ} {ys : List (Fin u)}

open CVP.PairStream (keyed middleStep)

/-- Ordered answers, retaining both the ID interpretation and any payload decoding. -/
structure KeyedResult (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (key : Fin u → κ) [DecidableEq κ] (m : Memory) : Prop where
  physical : Result p a side m
  exact : a.Exact key
  trace : Trace key side (List.finRange u) (middlePass a side).out
  triggers : (middlePass a side).out.Pairwise (fun l r => l.1 < r.1)
  distinct : ((middlePass a side).out.map fun t => key t.1).Nodup
  numbered : (middlePass a side).out.map (decode key id) =
    (CVP.PairStream.run (keyed middleStep) (fun _ => .vacant)
      ((List.finRange u).map (event key side id))).2

theorem Result.keyed [DecidableEq κ] {key : Fin u → κ} (r : Result p a side m)
    (ha : a.Exact key) : KeyedResult p a side key m := by
  obtain ⟨trace,order⟩ := middlePass_trace ha side
  refine ⟨r,ha,trace,order,?_,middlePass_exact ha side id⟩
  have unique := middle_nodup a side
  rw [List.Nodup, List.pairwise_map] at unique ⊢
  exact unique.imp fun {l r} ne eq => ne ((ha l.1 r.1).mpr eq)

theorem KeyedResult.decode_values [DecidableEq κ] {key : Fin u → κ}
    (r : KeyedResult p a side key m) (value : Fin u → α) :
    (middlePass a side).out.map (decode key value) =
      (CVP.PairStream.run (keyed middleStep) (fun _ => .vacant)
        ((List.finRange u).map (event key side value))).2 :=
  middlePass_exact r.exact _ _

theorem keyed_run [DecidableEq κ] {key : Fin u → κ} (ha : a.Exact key)
    (sp : Space w p u) (data : Input p a side m) :
    Runs w middle m (53*u+13) (footprint p a side) (KeyedResult p a side key) :=
  (middle_run sp data).result (fun _ _ r => r.keyed ha)

/-- The same physical output list recovers the original event semantics and
the semantics with every payload replaced by its unique occurrence ID. -/
theorem events_run [DecidableEq κ] (xs : Events κ α) (lay : Layout xs.length)
    (ha : lay.Exact (keys xs)) (sp : Space w p xs.length)
    (data : Input p lay (sides xs) m) :
    Runs w middle m (53*xs.length+13) (footprint p lay (sides xs)) (fun z =>
      KeyedResult p lay (sides xs) (keys xs) z ∧
      (middlePass lay (sides xs)).out.map (decode (keys xs) id) =
        (CVP.PairStream.run (keyed middleStep) (fun _ => .vacant) (numbered xs)).2 ∧
      (middlePass lay (sides xs)).out.map (decode (keys xs) (values xs)) =
        (CVP.PairStream.run (keyed middleStep) (fun _ => .vacant) xs).2) :=
  (keyed_run ha sp data).result fun _ _ r => ⟨r,middle_ids xs lay ha,middle_decoded xs lay ha⟩

def byHome (f : Fin u → ℕ) : Layout u := ⟨Slots.home f, Slots.home_lt f⟩

theorem byHome_exact (f : Fin u → ℕ) : (byHome f).Exact f := Slots.home_eq_iff f

/-- Only the five argument words and the two input columns are consumed.
The sorted order is used to certify the dictionary, never to traverse events. -/
theorem partition_run (part : Slots.Partition f ys h) (sp : Space w p u)
    (extra : Extra p side m) (rows : m 202 = (u : ℤ)) (ptr : m 207 = (p.home : ℤ))
    (dict : Pilot.B.KeysAt m p.home h) :
    Runs w middle m (53*u+13) (footprint p (byHome f) side)
      (KeyedResult p (byHome f) side f) := by
  rw [part.canonical] at dict
  exact keyed_run (byHome_exact f) sp ⟨extra,rows,ptr,dict⟩

theorem after_slots_exact (sp : Space w p u) (extra : Extra p side m)
    (r : Slots.Result src dst p.home f ys m) :
    Exact w middle m (ticks (byHome f) side) (footprint p (byHome f) side)
      (KeyedResult p (byHome f) side f) := by
  have data : Input p (byHome f) side m := ⟨extra,r.saved.rows,r.saved.table,r.stored⟩
  exact (middle_exact sp data).mono (Finset.Subset.refl _)
    (fun _ _ result => result.keyed (byHome_exact f))

theorem after_slots_run (sp : Space w p u) (extra : Extra p side m)
    (r : Slots.Result src dst p.home f ys m) :
    Runs w middle m (53*u+13) (footprint p (byHome f) side)
      (KeyedResult p (byHome f) side f) :=
  partition_run r.partition sp extra r.saved.rows r.saved.table r.stored

end CVPRelease.Middle
