import ExactCVP.ReleaseNetBoundsBoundary

/-!
# Widths on the existing physical decoder

The proof uses the linked suffix of the original run. The prefix condition
and preservation outside the written set are those of 'Decode.Returned'.
Only committed cells are charged as parsed data. On rejection the remaining
destination cells can contain arbitrary old values.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State EveryExecution)
open RSA.RAM.Lib.Compose (Runs)

variable {m n L H F p out d : ℕ} {P S : Program} {T : Cost}
  {s : State} {ν : PMF (Exit Mark)} {y : Exit Mark} {c : NetTape.Call m n}

/-- The semantic observation, written prefix and charged physical return
refer to the same path. The suffix retains its exact steps, placement,
write restriction and frame as well as the compositional run certificate. -/
structure ExitBounds (P S : Program) (T : Cost) (F p out d : ℕ) (s : State)
    (c : NetTape.Call m n) (L H : ℕ) (y : Exit Mark) : Prop where
  supported : NetCall.unpack (Decode.observe n d y.state.mem) ∈
    (NetCall.service S T c.query).support
  arithmetic : DecodeBounds c (NetCall.unpack (Decode.observe n d y.state.mem)) L H
  count : (y.state.mem 11).toNat < replyBits L H
  committed : ∀ i < (y.state.mem 11).toNat,
    (y.state.mem (d+i)).natAbs.size ≤ replyBits L H ∧
      Decode.Stored P s y.ticks (d+i) (y.state.mem (d+i))
  accepted : y.state.mem 2 = 1 →
    DecodeBounds c (fun i => y.state.mem (d+i.val)) L H
  rejected : y.state.mem 2 = 0 →
    c.decode (NetCall.unpack (Decode.observe n d y.state.mem)) = 0
  elapsed : let l := (svpBits c.query).length
            y.state.time ≤ s.time + Decode.price F p s.pc S.length l (T n l)
  peak : let l := (svpBits c.query).length
         y.state.peak ≤ s.peak + 2 * Decode.price F p s.pc S.length l (T n l)
  suffix : let C := ShortBits.cap (svpBits c.query).length
           ∃ z : Exit Mark, ∃ fs tail j, y.value = z.value ∧ y.ticks = z.ticks + j ∧
             Decode.Returned P F out d n C y.value.guest.mem z.state y.state fs tail j ∧
             Runs (Decode.window F C) Decode.text z.state.mem (Decode.fuel C)
               (Parse.Dynamic.domain d fs.length)
               (Decode.Result n C out d y.value.guest.mem fs tail)

theorem exit_bounds (hc : RequestBounds c L H)
    (r : Decode.Run P S F p out d n s (svpBits c.query) (T n (svpBits c.query).length) ν)
    (hy : y ∈ ν.support) : ExitBounds P S T F p out d s c L H y := by
  have hs : NetCall.unpack (Decode.observe n d y.state.mem) ∈
      (NetCall.service S T c.query).support := by
    rw [NetCall.service, Decode.kernel, ← r.replyLaw]
    exact (PMF.mem_support_map_iff ..).mpr
      ⟨_, (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩, rfl⟩
  have hd := service_decode hc hs
  obtain ⟨_, _, link⟩ := r.linked
  obtain ⟨z, _, same, fs, tail, j, ret, ticks⟩ := link y hy
  have count : (y.state.mem 11).toNat = fs.length := by
    rw [ret.result.parsed.count, Int.toNat_natCast]
  refine ⟨hs, hd, count.trans_lt (ret.count_lt.trans_le hc.cap), ?_, ?_, ?_,
    (r.valid y hy).elapsed, (r.valid y hy).peak,
    ⟨z, fs, tail, j, same, ticks, ret, ret.runs⟩⟩
  · intro i hi
    obtain ⟨_, width, le⟩ := ret.result.parsed.field i (hi.trans_eq count)
    obtain ⟨l, hl, t, ht, live, hit, addr, val, _⟩ := r.store_on_path hy i hi
    exact ⟨(width.trans le).trans (ret.source.short.le.trans hc.cap),
      l, hl, t, ht, live, hit, addr, val⟩
  · intro ok
    rw [Decode.observe, ite_eq_left ok] at hd
    exact hd
  · intro bad
    rw [r.observed hy]
    exact rejected_guest c ((r.reject_iff hy).mp bad)

/-- The same law and width certificate at arbitrary placement for any
time-bounded program. There is no new memory or success premise. -/
theorem placed {A : Basis m n} {bits : NetTape.Tape n H}
    (req : NetTape.prepare A H bits = .ask c)
    (pl : Placed P s.pc (Decode.code s.pc S))
    (st : Decode.Start F p out d n s (svpBits c.query))
    (bounds : let x := svpBits c.query
              let b := T n x.length
              EveryExecution S x (b+1) b b (fun _ => True)) :
    let x := svpBits c.query
    ∃ μ, Decode.Run P S F p out d n s x (T n x.length) μ ∧
      μ.map (fun y => c.decode (NetCall.unpack (Decode.observe n d y.state.mem))) =
        NetTape.answer (NetCall.service S T) (.ask c) ∧
      ∀ y ∈ μ.support, ExitBounds P S T F p out d s c (svpBits A).length H y := by
  intro x
  obtain ⟨μ, r⟩ := Decode.total pl st bounds
  refine ⟨μ, r, ?_, fun _ hy => exit_bounds (prepare req) r hy⟩
  change _ = (NetCall.service S T c.query).map c.decode
  rw [NetCall.service, Decode.kernel, ← r.replyLaw, PMF.map_comp, PMF.map_comp]
  rfl

end CVPRelease.NetBounds
