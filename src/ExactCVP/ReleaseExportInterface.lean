import ExactCVP.ReleaseExportBounds

/-!
# Placed library certificates and an exact width decomposition

The five named texts implement every non-branch instruction. The linking
jumps use the retained ABI one, avoiding a write to caller address 256.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out pc cap n : ℕ} {P : Program} {s t : State} {g m : Memory} {xs : List ℕ}

/-- One fixed library fragment, its full write prefix, and its actual
elapsed time at this placement, for any incoming clock and peak. -/
structure TextAt (P : Program) (pc : ℕ) (text : Text) (m u : Memory)
    (k c : ℕ) (E : Finset ℕ) : Prop where
  placed : Placed P pc (fragment ctl (lowered text) pc)
  runs : ∃ w, Runs w text m k E (fun v => v = u)
  writes : PrefixIn text m k E
  same : SameOutside E m u
  exec : ∀ s : State, s.pc = pc → s.mem = m → s.halted = false →
    ∃ t, Clear.Path P s t k c E ∧ t.pc = pc+k ∧ t.mem = u

theorem textAt {ops : Ops} {E : Finset ℕ} (det : Fixed ops)
    (pl : Placed P pc (emit ops)) (wr : writesIn E ops m) :
    TextAt P pc (block ops) m (evalBlock ops m) ops.length (Address.blockCharge ops m) E := by
  obtain ⟨w, _, cert, pre, same⟩ := certified det wr
  refine ⟨by rw [fragment_emit]; exact pl, ⟨w, cert⟩, pre, same, ?_⟩
  rintro s start rfl live
  obtain ⟨t, path, stop, mem⟩ := run_block det wr live start pl 0
  exact ⟨t, path.toPath, stop, mem⟩

/-- Independent certificates at the five offsets. The incoming memory
argument of each is its own pre-state. No control-flow reachability
hypothesis is needed to use any individual block. -/
theorem text_certificates (pl : Placed P pc (code pc)) (h : Input F out cap g xs m) :
    TextAt P pc probeText m (evalBlock probeOps m) 4 (probeCost F cap (g 0)) (writes out 0) ∧
    TextAt P (pc+6) countText m (evalBlock countOps m) 1
      (Address.blockCharge countOps m) (writes out 0) ∧
    TextAt P (pc+8) acceptText m (evalBlock acceptOps m) 2
      (Address.blockCharge acceptOps m) (writes out 0) ∧
    TextAt P (pc+19) rejectText m (evalBlock rejectOps m) 1
      (Address.blockCharge rejectOps m) (writes out 0) ∧
    ∀ j, m 223 = ↑(j+1 : ℕ) →
      TextAt P (pc+12) bodyText m (evalBlock bodyOps m) 6
        (bodyCost F out j (g (j+1))) (bodyWrites out j) := by
  have l := layout pl
  rw [← probe_charge h]
  refine ⟨textAt probe_fixed l.probe (probe_writes out m),
    textAt count_fixed l.count (count_writes out m),
    textAt accept_fixed l.accept (accept_writes h),
    textAt reject_fixed l.reject (reject_writes h), ?_⟩
  intro j count
  rw [← body_charge h count]
  exact textAt body_fixed l.body (body_writes h count)

/-- The occurrence list in the operational trace and the charge sum agree
even when the data are zero, negative, or repeated at distinct addresses. -/
theorem source_sum (im : Image F g xs m) (n : ℕ) :
    ((sources F n).map (fun a => bits (m a))).sum = payloadBits n g := by
  induction n with
  | zero => simp [sources, payloadBits]
  | succ n ih =>
    rw [sources, List.map_cons, List.sum_cons, ih, im.values, payloadBits, payloadBits,
      Finset.sum_range_succ, Nat.add_comm]

theorem roundCost_split (F out pc j : ℕ) (z : ℤ) :
    roundCost F out pc j z = roundCost F out pc j 0 + 2 * bits z := by
  unfold roundCost bodyCost
  rw [show bits 0 = 0 from rfl]
  omega

/-- Payload-dependent time is exactly twice the actual read widths. -/
theorem loopCost_split (F out pc n : ℕ) (g : Memory) :
    loopCost F out pc n g = loopCost F out pc n 0 + 2 * payloadBits n g := by
  have eq : ∀ j, roundCost F out pc j (g (j+1)) =
      roundCost F out pc j ((0 : Memory) (j+1)) + 2 * bits (g (j+1)) :=
    fun j => roundCost_split F out pc j _
  simp only [loopCost, eq, Finset.sum_add_distrib, ← Finset.mul_sum, payloadBits, Nat.add_assoc]

/-- The charged read widths below are computed in the original memory.
All visits are distinct and the payload is loaded in descending order. -/
theorem Returned.exact_copy (r : Returned P F out pc cap g xs s t)
    (ok : Valid cap xs.length (g 0)) :
    let k := (g 0).toNat
    let addrs := sources F k
    let widths := (addrs.map (fun a => bits (s.mem a))).sum
    Visits F P s t (12+8*k) (F :: addrs) ∧ (F :: addrs).Nodup ∧
    bits (s.mem F) + widths ≤ space g ∧
    t.time = s.time + guardCost F pc cap xs.length (g 0) + acceptCost out (g 0) +
      loopCost F out pc k 0 + 2 * widths := by
  intro k addrs widths
  have stepCount : steps cap xs.length (g 0) = 12+8*k := by
    have hn : ¬g 0 < 0 := not_lt.mpr ok.1
    have hc : ¬(cap : ℤ) < g 0 := not_lt.mpr ok.2.1
    rw [steps, guardSteps, ite_eq_left ok, ite_eq_right hn, ite_eq_right hc, loopSteps]
    unfold k
    omega
  have original := (r.prefix_frame 0 (Nat.zero_le _) s ((PMF.mem_support_pure_iff ..).mpr rfl)).2
  have eq : widths = payloadBits k g := source_sum original.image k
  have head : s.mem F = g 0 := original.image.values 0
  refine ⟨?_, sources_nodup .., by rw [head, eq]; exact read_bits_le_space k g, ?_⟩
  · have v := r.path.visits
    rw [stepCount, copied, ite_eq_left ok] at v
    exact v
  · rw [r.path.time, bill, ite_eq_left ok, loopCost_split, eq]
    simp only [k, Nat.add_assoc]

end CVPRelease.Export
