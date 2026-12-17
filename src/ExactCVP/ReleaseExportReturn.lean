import ExactCVP.ReleaseExportCost

/-!
# Live return, error behavior and reproduction of stored replies
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out pc cap n : ℕ} {g m u : Memory} {xs : List ℕ} {P : Program}
  {s t : State} {reply : List Bool}

/-- The mathematical view of the output, with the header at logical zero.
This only changes the origin for the public specification. -/
noncomputable def view (out : ℕ) (m : Memory) : Memory :=
  Finsupp.comapDomain (fun i => out+i) m (fun _ _ _ _ eq => Nat.add_left_cancel eq)

theorem view_apply (out : ℕ) (m : Memory) (i : ℕ) : view out m i = m (out+i) := rfl

theorem Result.good (r : Result out cap n g u) (ok : Valid cap n (g 0)) :
    u 224 = 1 ∧ u out = g 0 ∧ Payload out (g 0).toNat g u := by
  have eq : copied cap n (g 0) = (g 0).toNat := ite_eq_left ok
  exact ⟨r.status.trans (ite_eq_left ok),
    by rw [r.header, eq, Int.toNat_of_nonneg ok.1], by rw [← eq]; exact r.payload⟩

theorem Result.bad (r : Result out cap n g u) (bad : ¬Valid cap n (g 0)) :
    u 224 = 0 ∧ u out = 0 := by
  exact ⟨r.status.trans (ite_eq_right bad), by rw [r.header, copied, ite_eq_right bad, Nat.cast_zero]⟩

theorem valid_of_stores (im : Image F g xs m) (stored : Spec.Stores g reply)
    (fits : reply.length ≤ cap) : Valid cap xs.length (g 0) := by
  have len := Heap.output_length_le im stored.1
  have nonneg := stored.1.1
  rw [← stored.2, readBits, List.length_ofFn] at fits
  unfold Valid
  omega

/-- Transport through the signed header and each actual tagged cell.
No condition is placed on the memory after the end of the reply. -/
theorem Result.stores (r : Result out cap xs.length g u) (im : Image F g xs m)
    (stored : Spec.Stores g reply) (fits : reply.length ≤ cap) :
    u 224 = 1 ∧ Spec.Stores (view out u) reply := by
  obtain ⟨status, header, payload⟩ := r.good (valid_of_stores im stored fits)
  have hd : view out u 0 = g 0 := header
  have word (i : ℕ) (hi : i < (g 0).toNat) : view out u (1+i) = g (1+i) := by
    rw [view_apply, ← Nat.add_assoc, payload i hi]
  refine ⟨status, ⟨by rw [hd]; exact stored.1.1, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    rw [hd] at hi
    rw [word i hi]
    exact stored.1.2 ⟨i, hi⟩
  · rw [← stored.2, readBits, readBits]
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_ofFn, hd]
    · intro i _ hi
      rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, word i hi]

/-- The physical tag convention is 1 for false and 2 for true. -/
theorem tags_of_stores (stored : Spec.Stores (view out u) reply) :
    u out = (reply.length : ℤ) ∧
      ∀ i : Fin reply.length, u (out+1+i.val) = if reply[i] then 2 else 1 := by
  obtain ⟨wf, rfl⟩ := stored
  constructor
  · rw [readBits, List.length_ofFn, Int.toNat_of_nonneg wf.1]
    rfl
  · rintro ⟨i, hi⟩
    rw [readBits, List.length_ofFn] at hi
    have tag := wf.2 ⟨i, hi⟩
    change view out u (1+i) = 1 ∨ view out u (1+i) = 2 at tag
    rw [Nat.add_assoc, ← view_apply]
    rcases tag with h | h <;> simp [readBits, h]

/-- Low host cells outside the allowed output interval and temporary bank. -/
def OutputFrame (F out cap : ℕ) (m u : Memory) : Prop :=
  ∀ a < F, (a < 220 ∨ 240 ≤ a) → (a < out ∨ out+cap < a) → u a = m a

theorem output_frame (le : n ≤ cap) (fr : SameOutside (writes out n) m u) (F : ℕ) :
    OutputFrame F out cap m u := by
  intro a _ ha ho
  exact fr a (by rw [mem_writes]; omega)

/-- The execution, memory contract and both resource bounds refer to one
and the same final state. The footprint excludes unused buffer capacity. -/
structure Returned (P : Program) (F out pc cap : ℕ) (g : Memory) (xs : List ℕ)
    (s t : State) : Prop where
  path : Trip F P s t (steps cap xs.length (g 0)) (bill F out pc cap xs.length g)
    (writes out (copied cap xs.length (g 0))) (F :: sources F (copied cap xs.length (g 0)))
  stop : t.pc = pc + (code pc).length
  result : Result out cap xs.length g t.mem
  retained : Input F out cap g xs t.mem
  frame : OutputFrame F out cap s.mem t.mem
  fuel : steps cap xs.length (g 0) ≤ budget F pc cap xs.length g
  time : t.time ≤ s.time + budget F pc cap xs.length g

/-- Export in an arbitrary surrounding program and from an arbitrary live
state. The guest, scratch bank, and old output words are unrestricted. -/
theorem run_export (live : s.halted = false) (start : s.pc = pc)
    (pl : Placed P pc (code pc)) (regs : Guest.Regs F xs.length s.mem)
    (im : Image F g xs s.mem) (dst : s.mem 216 = (out : ℤ))
    (limit : s.mem 217 = (cap : ℤ)) (low : 257 ≤ out) (room : out+1+cap ≤ F) :
    ∃ t, Returned P F out pc cap g xs s t := by
  have h : Input F out cap g xs s.mem := ⟨regs, im, dst, limit, low, room⟩
  obtain ⟨t, path, stop, result⟩ := run_physical pl live start h
  have le := (copied_le cap xs.length (g 0)).trans (min_le_left ..)
  have cost := bill_le room pc xs.length g
  exact ⟨t, path, stop, result, h.preserve le path.frame, output_frame le path.frame F,
    (steps_le_bill ..).trans cost, path.time.le.trans (Nat.add_le_add_left cost _)⟩

namespace Returned

theorem stores (r : Returned P F out pc cap g xs s t)
    (stored : Spec.Stores g reply) (fits : reply.length ≤ cap) :
    t.mem 224 = 1 ∧ Spec.Stores (view out t.mem) reply :=
  r.result.stores r.retained.image stored fits

theorem prefix_frame (r : Returned P F out pc cap g xs s t)
    (j : ℕ) (hj : j ≤ steps cap xs.length (g 0)) (v : State) (hv : v ∈ (run P j s).support) :
    SameOutside (writes out (copied cap xs.length (g 0))) s.mem v.mem ∧
    Input F out cap g xs v.mem := by
  have fr := r.path.writes.frame j hj v hv
  have sub := (copied_le cap xs.length (g 0)).trans (min_le_left ..)
  have back : SameOutside (writes out (copied cap xs.length (g 0))) t.mem s.mem :=
    fun a ha => (r.path.frame a ha).symm
  exact ⟨fr, (r.retained.preserve sub back).preserve sub fr⟩

/-- On any rejected header there is no access above F, even at a proper
prefix. The output payload and all higher addresses are untouched. -/
theorem rejected (r : Returned P F out pc cap g xs s t)
    (bad : ¬Valid cap xs.length (g 0)) :
    t.mem 224 = 0 ∧ t.mem out = 0 ∧
    SameOutside (writes out 0) s.mem t.mem ∧
    Visits F P s t (steps cap xs.length (g 0)) [F] ∧
    AtSteps P (steps cap xs.length (g 0)) s
      (fun v i => ∀ a ∈ memoryAddresses v i, a ≤ F) := by
  have path := r.path
  rw [copied, ite_eq_right bad, sources] at path
  refine ⟨(r.result.bad bad).1, (r.result.bad bad).2, path.frame, path.visits, ?_⟩
  intro j hj v hv live i hi a ha
  by_cases low : a < F
  · exact low.le
  · exact (List.mem_singleton.mp (path.visits.atSteps j hj v hv live i hi a ha
      (Nat.le_of_not_lt low))).le

theorem peak (r : Returned P F out pc cap g xs s t) (well : WellFormed s) :
    t.peak ≤ s.peak + 2 * budget F pc cap xs.length g := by
  have h := peak_le_initial_plus_twice_elapsed P _ s t well (by
    rw [r.path.run_eq, PMF.mem_support_pure_iff])
  have := r.time
  omega

end Returned
end CVPRelease.Export
