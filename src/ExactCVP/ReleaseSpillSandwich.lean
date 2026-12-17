import ExactCVP.ReleaseSpillPlaced

/-!
# Saving across a physical computation

The middle run may overwrite the entire low bank and need only return
the saved cells intact. Its exit PC and reload pointer can differ from the
entry PC and save pointer. The two fragments run in the same caller program.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Equality is required only at the endpoints of the middle run. -/
def Kept (p n : ℕ) (a b : Memory) : Prop := ∀ i < n, b (p+i) = a (p+i)

/-- An actual branch of the entire computation, with its two intermediate
states exposed. The common width is that of the original register words. -/
structure Sandwich (H : Program) (h g : Reg) (p : ℕ) (rs : List Reg)
    (w n : ℕ) (s a b t : State) : Prop where
  save : Return H .save h p rs w s a
  middle : b ∈ (run H n a).support
  kept : Kept p rs.length a.mem b.mem
  restore : Return H .restore g p rs w b t

variable {H : Program} {h g r : Reg} {p w n j : ℕ} {rs : List Reg} {s a b t : State}

/-- A conventional disjoint frame for the middle is sufficient, though
the sandwich theorem itself also allows temporary changes to the cells. -/
theorem Kept.of_frame {E : Finset ℕ} {x y : Memory}
    (fr : SameOutside E x y) (sep : Disjoint E (rg p n)) : Kept p n x y := by
  intro i hi
  exact fr _ (fun e => Finset.disjoint_left.mp sep e (mem_rg.mpr ⟨by omega, by omega⟩))

theorem Return.reload_fits (q : Return H .save h p rs w s a)
    (kept : Kept p rs.length a.mem b.mem) : Fits .restore p rs b.mem w := by
  intro i hi
  rw [src, kept i hi, q.saved i hi]
  exact q.fits i hi

namespace Sandwich

variable (x : Sandwich H h g p rs w n s a b t)
include x

theorem ordered (i : ℕ) (hi : i < rs.length) :
    t.mem rs[i].val = s.mem rs[i].val :=
  (x.restore.reloaded i hi).trans ((x.kept i hi).trans (x.save.saved i hi))

theorem recovered (hr : r ∈ rs) : t.mem r.val = s.mem r.val := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact x.ordered i hi

theorem cell (i : ℕ) (hi : i < rs.length) : t.mem (p+i) = s.mem rs[i].val := by
  have := x.save.high
  exact (x.restore.restore_high (by omega)).trans ((x.kept i hi).trans (x.save.saved i hi))

/-- Even the least possible data width is unchanged by the middle. -/
theorem width_eq : width .restore p rs b.mem = width .save p rs s.mem := by
  unfold width
  apply Finset.sup_congr rfl
  intro i _
  rw [src, src, x.kept i.val i.isLt, x.save.saved i.val i.isLt]

/-- The endpoint occurs at the sum of the three actual instruction counts. -/
theorem supported : t ∈ (run H (3*rs.length + n + 3*rs.length) s).support := by
  rw [run_add, x.save.resume]
  exact (PMF.mem_support_bind_iff ..).mpr
    ⟨b, x.middle, by rw [x.restore.run_eq, PMF.mem_support_pure_iff]⟩

theorem run_eq (mid : run H n a = PMF.pure b) :
    run H (3*rs.length + n + 3*rs.length) s = PMF.pure t := by
  rw [run_add, x.save.resume, mid, PMF.pure_bind, x.restore.run_eq]

theorem clock : t.time = s.time + bill .save h rs s.mem +
    (b.time - a.time) + bill .restore g rs b.mem := by
  have mono := FasterSVP.RAM.run_time_mono H n a b x.middle
  rw [x.restore.clock, ← x.save.clock, Nat.add_sub_of_le mono]

theorem paid : t.time ≤ s.time + (b.time - a.time) +
    2 * costBound rs.length w (addressBits (p+rs.length)) := by
  have := x.save.paid
  have := x.restore.paid
  omega

/-- The optional middle frame composes without constraining how the
middle performed its work. The reloaded registers have their original values. -/
theorem frame {E : Finset ℕ} (mid : SameOutside E a.mem b.mem) :
    SameOutside (writes .save h p rs ∪ E ∪ {(scratch g).val}) s.mem t.mem := by
  intro k hk
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hk
  by_cases hr : k ∈ registers rs
  · obtain ⟨r, member, rfl⟩ := mem_registers.mp hr
    exact x.recovered member
  · have out : k ∉ writes .restore g p rs :=
      fun hmem => (Finset.mem_insert.mp hmem).elim hk.2 hr
    exact (x.restore.frame _ out).trans ((mid _ hk.1.2).trans (x.save.frame _ hk.1.1))

end Sandwich

/-- Place the reload at the PC reached on any supported branch. There
is no input bound on the new register values or on the middle's charge. -/
theorem Return.around (q : Return H .save h p rs w s a) (ok : Valid g rs)
    (mid : b ∈ (run H n a).support) (kept : Kept p rs.length a.mem b.mem)
    (ptr : b.mem g.val = (p : ℤ)) (live : b.halted = false)
    (pl : Guest.Placed H b.pc (restoreCode rs g)) :
    ∃ t, Sandwich H h g p rs w n s a b t := by
  obtain ⟨t, last⟩ := placed ok q.high ptr (q.reload_fits kept) live pl
  exact ⟨t, q, mid, kept, last⟩

/-- Start with just the physical save input. The continuation applies to
any middle duration, supported outcome and valid reload pointer register. -/
theorem sandwich (ok : Valid h rs) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc (saveCode rs h)) :
    let w := width .save p rs s.mem
    ∃ a, Return H .save h p rs w s a ∧
      ∀ {n : ℕ} {b : State} {g : Reg}, Valid g rs → b ∈ (run H n a).support →
        Kept p rs.length a.mem b.mem → b.mem g.val = (p : ℤ) → b.halted = false →
        Guest.Placed H b.pc (restoreCode rs g) →
        ∃ t, Sandwich H h g p rs w n s a b t ∧
          t ∈ (run H (3*rs.length+n+3*rs.length) s).support ∧
          (∀ r ∈ rs, t.mem r.val = s.mem r.val) ∧
          t.time ≤ s.time + (b.time-a.time) + 2*costBound rs.length w (addressBits (p+rs.length)) := by
  intro w
  obtain ⟨a, q⟩ := save_placed ok high ptr live pl
  refine ⟨a, q, ?_⟩
  intro n b g legal mid kept base running site
  obtain ⟨t, x⟩ := q.around legal mid kept base running site
  exact ⟨t, x, x.supported, fun _ hr => x.recovered hr, x.paid⟩

/-- A deterministic middle gives a deterministic run of the concatenated
durations, including when the middle immediately falls through. -/
theorem sandwich_pure (q : Return H .save h p rs w s a) (ok : Valid g rs)
    (mid : run H n a = PMF.pure b) (kept : Kept p rs.length a.mem b.mem)
    (ptr : b.mem g.val = (p : ℤ)) (live : b.halted = false)
    (pl : Guest.Placed H b.pc (restoreCode rs g)) :
    ∃ t, Sandwich H h g p rs w n s a b t ∧
      run H (3*rs.length+n+3*rs.length) s = PMF.pure t ∧
      (∀ r ∈ rs, t.mem r.val = s.mem r.val) ∧ t.pc = b.pc + 3*rs.length ∧
      t.halted = false := by
  have seen : b ∈ (run H n a).support := by rw [mid, PMF.mem_support_pure_iff]
  obtain ⟨t, x⟩ := q.around ok seen kept ptr live pl
  exact ⟨t, x, x.run_eq mid, fun _ hr => x.recovered hr, x.restore.next, x.restore.live⟩

/-- If all branches return to suitable reload sites, this characterizes
the entire support. No assumption of a deterministic middle is needed. -/
theorem sandwich_support (q : Return H .save h p rs w s a) (ok : Valid g rs)
    (exit : ∀ b ∈ (run H n a).support, Kept p rs.length a.mem b.mem ∧
      b.mem g.val = (p : ℤ) ∧ b.halted = false ∧ Guest.Placed H b.pc (restoreCode rs g)) :
    t ∈ (run H (3*rs.length+n+3*rs.length) s).support ↔
      ∃ b, Sandwich H h g p rs w n s a b t := by
  constructor
  · intro seen
    rw [run_add, q.resume, PMF.mem_support_bind_iff] at seen
    obtain ⟨b, hb, last⟩ := seen
    obtain ⟨kept, ptr, live, pl⟩ := exit b hb
    obtain ⟨u, x⟩ := q.around ok hb kept ptr live pl
    rw [x.restore.run_eq, PMF.mem_support_pure_iff] at last
    exact ⟨b, last.symm ▸ x⟩
  · rintro ⟨_, x⟩
    exact x.supported

#print axioms sandwich
#print axioms sandwich_pure
#print axioms sandwich_support
#print axioms Sandwich.frame
#print axioms Sandwich.clock
#print axioms Sandwich.width_eq
#print axioms Kept.of_frame

end CVPRelease.Spill
