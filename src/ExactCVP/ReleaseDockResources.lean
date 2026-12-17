import ExactCVP.ReleaseDockLocal

/-! # Bounds for every actual prefix, including indirect transfers -/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {H : Program} {s t z : State} {src base N w j k B' L : ℕ} {A B C : HighBits.Edge N}

private theorem addr_of_bounds {cells width : ℕ} {u : Memory} {i : Instr}
    (h : LinftySVP.WordRAM.Compiler.InstructionBounds cells width u i) :
    ∀ a ∈ memoryAddresses u i, a < cells := by
  cases i <;> simp [LinftySVP.WordRAM.Compiler.InstructionBounds, memoryAddresses] at h ⊢ <;>
    tauto

/-- Records equality for an unchanged word even when the caller left a
value far larger than any operand of the charged execution. -/
structure Prefix (s z : State) (src base w : ℕ) (A B C : HighBits.Edge N) : Prop where
  live : z.halted = false
  frame : SameOutside (writes base N) s.mem z.mem
  resident : Resident src base w A B C z.mem
  words : ∀ i, z.mem i = s.mem i ∨
    i ∈ writes base N ∧ bits (z.mem i) ≤ 2*((window base N w).env 0).width
  clock : z.time ≤ s.time + (charge base N w s.pc).time
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  storage : space z.mem ≤ max s.peak (space s.mem) + 2*(z.time-s.time)

namespace Return

variable (r : Return H s t k src base w A B C)
include r

theorem frame_at (hj : j ≤ k) (hz : z ∈ (run H j s).support) :
    SameOutside (writes base N) s.mem z.mem :=
  r.path.writes.frame j hj z hz

theorem intermediate (hj : j ≤ k) (hz : z ∈ (run H j s).support) (i : ℕ) :
    z.mem i = s.mem i ∨
      i ∈ writes base N ∧ bits (z.mem i) ≤ 2*((window base N w).env 0).width := by
  by_cases h : i ∈ writes base N
  · exact (r.reads.prefix_words hj hz i).imp_right (fun le => ⟨h,le⟩)
  · exact .inl (r.frame_at hj hz i h)

theorem prefix_at (hj : j ≤ k) (hz : z ∈ (run H j s).support) :
    Prefix s z src base w A B C := by
  have fr := r.frame_at hj hz
  obtain ⟨live,clock⟩ := before_return r.run_eq r.live hj hz
  refine ⟨live, fr, r.entry.keep fr, r.intermediate hj hz, clock.trans r.time_le, ?_, ?_⟩
  all_goals
    by_cases pos : 0 < j
    · obtain ⟨well,peak⟩ := after_first r.site r.start pos hz
      first | exact peak | exact le_trans well peak
    · obtain rfl : j = 0 := by omega
      obtain rfl : z = s := (PMF.mem_support_pure_iff ..).mp hz
      omega

/-- Every read and write address is strictly below the first unused
cell. The operand list also includes effective load values and jump tests. -/
theorem accesses : AtSteps H k s fun u i =>
    (∀ a ∈ memoryAddresses u i, a < dst base N) ∧
    ∀ x ∈ operands u i, bits x ≤ ((window base N w).env 0).width := by
  intro l hl y hy on i fetch
  have b := (r.span _ le_rfl).prefix l hl y hy on i fetch
  exact ⟨addr_of_bounds b, r.reads l hl y hy on i fetch⟩

theorem preserved (hj : j ≤ k) (hz : z ∈ (run H j s).support) :
    ShiftBlock.Registers src base N z.mem ∧ BlockABI.SignedAt z.mem src A B C ∧
    Guest.Clean (dst base N) z.mem ∧
    Guest.Clean (bank base N (height (encode A B C))) z.mem ∧
    ∀ i, 257 ≤ i → (i < base ∨ dst base N ≤ i) → z.mem i = s.mem i := by
  have a := (r.prefix_at hj hz).resident
  refine ⟨a.regs, a.signed, a.clean, fun i hi => a.clean i ((dst_le_bank ..).trans hi), ?_⟩
  intro i high outside
  exact r.frame_at hj hz i (by rw [mem_writes]; omega)

/-- A single envelope for an arbitrary collection of calls. The PC bound
uses the surrounding host's actual entry address, with no bound on host length. -/
theorem resources (hb : base.size ≤ B') (hl : s.pc.size ≤ L) :
    let d := scale N w B' L
    let cap := uniform N w B' L
    Adaptive.Move H (writes base N) cap s t ⟨k,t.time-s.time⟩ ∧
    PrefixBounds H s k (dst base N) (12*d) ∧
    (bank base N (height (encode A B C))).size ≤ B' + 3*w + 9*N.size + 43 ∧
    (∀ l ≤ k, ∀ y ∈ (run H l s).support,
      Prefix s y src base w A B C ∧ y.time ≤ s.time + cap.time ∧
      y.peak ≤ max s.peak (space s.mem) + 2*cap.time ∧
      ∀ i, y.mem i = s.mem i ∨ (i ∈ writes base N ∧ bits (y.mem i) ≤ 24*d)) := by
  intro d cap
  obtain ⟨fuel,price⟩ := charge_fits hb hl N w
  have wide : ((window base N w).env (s.pc+262)).width ≤ 12*d :=
    (Nat.le_add_right ..).trans (width_le hb hl N w)
  have words := (width_mono _ _).trans wide
  refine ⟨⟨r.path, r.move.bound.1.trans fuel, r.move.bound.2.trans price⟩,
    (r.span _ le_rfl).prefix.mono le_rfl wide, bank_le hb r.result.shifted.heightBound, ?_⟩
  intro l h y hy
  have pre := r.prefix_at h hy
  have time : y.time ≤ s.time + cap.time := pre.clock.trans (Nat.add_le_add_left price _)
  refine ⟨pre, time, pre.peak.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr time)) _), ?_⟩
  intro i
  exact (pre.words i).imp_right fun hi => ⟨hi.1, hi.2.trans (by omega)⟩

/-- Two certified returns from the same host state agree on the exact
breakpoint, even if the analyst supplied different coefficient widths. -/
theorem unique {w' k' : ℕ} {t' : State} (other : Return H s t' k' src base w' A B C) :
    k = k' ∧ t = t' := by
  have mem : t ∈ (run H k s).support := by rw [r.run_eq, PMF.mem_support_pure_iff]
  have mem' : t' ∈ (run H k' s).support := by rw [other.run_eq, PMF.mem_support_pure_iff]
  have eq : k = k' := by
    rcases le_total k k' with h | h
    · exact (other.first_entry h mem).mp (by rw [code_length, r.next])
    · exact ((r.first_entry h mem').mp (by rw [code_length, other.next])).symm
  rw [eq, other.run_eq, PMF.mem_support_pure_iff] at mem
  exact ⟨eq,mem⟩

end Return

#print axioms Return.intermediate
#print axioms Return.prefix_at
#print axioms Return.accesses
#print axioms Return.preserved
#print axioms Return.resources
#print axioms Return.unique

end CVPRelease.Dock
