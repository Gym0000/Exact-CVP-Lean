import ExactCVP.ReleaseRootPassPartition

/-! Composition at the actual return memory and decoding of arbitrary payloads. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

variable {P : Program} {s z : State} {L : ℕ} {α κ : Type*}

/-- Package the very same memory and clock index as a composable Runs
witness. In particular the caller can pin a continuation to z.mem. -/
theorem Placed.runs (h : Placed w L P s p a side B z) (sp : Space w p u B)
    (r : Ranks a f) (data : Input p a side B s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered root) s.pc)) (limit : s.pc+(lowered root).size ≤ L) :
    Runs w root s.mem (ticks a side B) (footprint p a side B)
      (fun v => v = z.mem ∧ Result p a side B v) := by
  obtain ⟨v,step,_,_,_⟩ := root_exact sp r data
  obtain ⟨t,mem,_,_,all⟩ := step s rfl
  have eq : z = t := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← (all P live code L limit).run,h.returned.span.run]
    simp)
  have hz : z.mem = v := eq ▸ mem
  rw [← hz] at step
  exact ⟨z.mem,ticks a side B,step,le_rfl,⟨rfl,h.returned.value⟩,
    h.returned.frame,h.returned.prefixIn⟩

/-- Both occurrence IDs and payloads decode from the same physical list.
There is no equality test on the payloads, which can repeat arbitrarily. -/
theorem events_run [DecidableEq κ] (xs : Events κ α)
    {a : Layout xs.length} {f : Fin xs.length → ℕ} (r : Ranks a f)
    (ha : a.Exact (keys xs)) (sp : Space w p xs.length B)
    (data : Input p a (sides xs) B m) :
    let res := rootPass a (sides xs) B
    Runs w root m (budget xs.length B) (footprint p a (sides xs) B) (fun v =>
      Result p a (sides xs) B v ∧ WordsAt v p.out (Burst.encode res.out) ∧
      res.out.map (decode (keys xs) id) =
        (CVP.PairStream.run (CVP.PairStream.keyed (CVP.PairStream.root id))
          (fun _ => CVP.PairStream.empty) (numbered xs)).2.take B ∧
      res.out.map (decode (keys xs) (values xs)) =
        (CVP.PairStream.run (CVP.PairStream.keyed (CVP.PairStream.root id))
          (fun _ => CVP.PairStream.empty) xs).2.take B) :=
  (ranked_run sp r data).result fun _ _ h =>
    ⟨h,h.out,root_ids xs a ha B,root_decoded xs a ha B⟩

/-- At most the charged budget of instructions, with the relative
logarithmic price evaluated at the actual data and program bounds. -/
structure Physical (w : Window) (L : ℕ) (P : Program) (s : State) (p : Bases)
    (a : Layout u) (side : Fin u → Bool) (B : ℕ) (z : State) : Prop
    extends Placed w L P s p a side B z where
  sameRun : Runs w root s.mem (ticks a side B) (footprint p a side B)
    (fun v => v = z.mem ∧ Result p a side B v)
  bound : ticks a side B ≤ 44*u+20*B+18
  charge : z.time ≤ s.time + logCharge w.hi L * ticks a side B
  idsOnce : (Middle.inRegion (p.tmp+2*u) (2*u) (schedule p a side B)).Nodup
  loads : idLoads p u (schedule p a side B) =
    (rootPass a side B).out.map (dest p a side ∘ oldID side)
  stop : z.mem 202 = (u : ℤ) ∨ z.mem 204 = 0

theorem physical_ranked (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B s.mem)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered root) s.pc))
    (limit : s.pc+(lowered root).size ≤ L) :
    ∃ z, Physical w L P s p a side B z := by
  obtain ⟨z,h⟩ := root_placed sp r data live code limit
  exact ⟨z,h,h.runs sp r data live code limit,ticks_le a side B,
    h.log_time sp r data live code limit,stores_once sp r side,schedule_loads sp r side,
    h.returned.value.stopped⟩

/-- Every consumed ID is still resident at its original write address,
including the trigger that filled the quota. -/
theorem Result.stored (res : Result p a side B m) (i : Fin u)
    (consumed : i.val < (rootPass a side B).events) :
    m (dest p a side i) = (i.val : ℤ) := by
  let k := (rootPass a side B).events
  let xs := earlier a side k (a.addr i) (side i)
  have mem : i ∈ xs := by
    apply List.mem_filter.mpr
    refine ⟨(List.mem_take_iff_idxOf_lt (List.mem_finRange i)).mpr ?_,by simp⟩
    rw [List.idxOf_finRange]
    exact consumed
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have le : k ≤ u := (rootPass_visits a side B).1
  have addr : dest p a side i = base p (a.addr i) (side i) + j := by
    have entries : xs.map (dest p a side) =
        List.range' (base p (a.addr i) (side i)) xs.length :=
      dest_map p a side _ _ le
    have h := congrArg (fun ys => ys[j]?) entries
    simpa [List.getElem?_eq_getElem, hj, eq] using h
  have idAt : m (base p (a.addr i) (side i) + j) = (xs[j].val : ℤ) :=
    Radix.ids_iff.mpr (res.cells.ids i (side i)) j hj
  rw [addr,idAt,eq]

end CVPRelease.RootPass
