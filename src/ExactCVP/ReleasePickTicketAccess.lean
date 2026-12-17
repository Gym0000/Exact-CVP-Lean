import ExactCVP.ReleasePickTicketSpace

/-! # Exact prefix length and bounds in the input bit sizes -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

open Weights.Pure (first)

/-- On acceptance the exact number of words packed is one plus the first
valid zero-based block index. This also applies to width zero. -/
theorem used_first {y : Weights.Tape T r} {k : Fin T} (h : firstAccepted T y = some k) :
    ∃ j : Fin r, used T y = j.val + 1 ∧ word (y j) = k.val ∧
      ∀ l, l < j → T ≤ word (y l) := by
  induction r with
  | zero => cases h
  | succ r ih =>
    rw [firstAccepted] at h
    rw [used]
    split
    next yes =>
      rw [dite_eq_left yes] at h
      obtain rfl := Option.some.inj h
      exact ⟨first, rfl, rfl, fun l hl => False.elim ((Fin.not_lt_zero l) hl)⟩
    next no =>
      rw [dite_eq_right no] at h
      obtain ⟨j, count, val, earlier⟩ := ih h
      refine ⟨j.succ, congrArg Nat.succ count, val, ?_⟩
      intro l
      cases l using Fin.cases with
      | zero => exact fun _ => le_of_not_gt no
      | succ l => exact fun hl => earlier l (Fin.succ_lt_succ_iff.mp hl)

/-- On the success path the additive cost of the binary search occurs once. -/
theorem Execution.first (f : Execution w P s z base src A i₀ x)
    {k : Fin (total A)} (h : firstAccepted (total A) (Weights.blocks x) = some k) :
    ∃ j : Fin r,
      word (Weights.blocks x j) = k.val ∧
      (∀ l, l < j → total A ≤ word (Weights.blocks x l)) ∧
      ticks A x = 20 + 7 * Nat.clog 2 (total A) +
        (j.val+1) * (9 * Nat.clog 2 (total A) + 16) + Ticket.ticks (Weights.cumulative A) k.val ∧
      (reads base src A x).map Prod.fst =
        (base+(n-1)) :: (List.range' src ((j.val+1) * Nat.clog 2 (total A)) ++
          (Lookup.probes base A k.val).map Prod.fst) ∧
      z.mem 215 = ((Weights.Pure.ticket A k).val : ℤ) ∧ z.mem 216 = 0 := by
  obtain ⟨j, count, val, earlier⟩ := used_first h
  refine ⟨j, val, earlier, ?_, ?_, ?_, ?_⟩
  · rw [ticks, loopTicks, h, count, extraTicks]
    omega
  · rw [reads_addresses, h, count, searchReads]
  · rw [f.result.answer, drawBits, Weights.Pure.draw, h]
  · rw [f.result.status, h]
    rfl

/-- Every physical load of a table word is either preparation or a search
midpoint, provided the tape has its own address range. -/
theorem Execution.table_reads (f : Execution w P s z base src A i₀ x)
    (sep : apart base n src (r * Nat.clog 2 (total A))) (i : Fin n) :
    Ticket.Loaded P s (ticks A x) (base+i.val) (Weights.cumulative A i : ℤ) ↔
      i.val = n-1 ∨ ∃ k, firstAccepted (total A) (Weights.blocks x) = some k ∧
        i ∈ Ticket.visits (Weights.cumulative A) k.val := by
  rw [f.loads, reads, loopReads, List.mem_cons, List.mem_append]
  constructor
  · rintro (last | bit | probe)
    · exact Or.inl (Nat.add_left_cancel (congrArg Prod.fst last))
    · have mem := List.mem_map_of_mem (f := Prod.fst) bit
      rw [stream_addresses, List.mem_range'_1] at mem
      have := Nat.mul_le_mul_right (Nat.clog 2 (total A))
        (used_le (T := total A) (Weights.blocks x))
      simp only at mem
      unfold apart at sep
      omega
    · cases he : firstAccepted (total A) (Weights.blocks x) with
      | none => rw [he] at probe; cases probe
      | some k =>
        rw [he, searchReads, Lookup.probes, Ticket.loadLog_mem] at probe
        obtain ⟨l, hl, eq, _⟩ := probe
        obtain rfl := Fin.ext (Nat.add_left_cancel eq)
        exact Or.inr ⟨k, rfl, hl⟩
  · rintro (last | ⟨k, he, hi⟩)
    · left
      have hn : 0 < n := by omega
      have e : Weights.cumulative A i = total A := by
        rw [Weights.Pure.total_eq, ← Lookup.total_eq A hn, Ticket.total]
        exact congrArg (Weights.cumulative A) (Fin.ext last)
      rw [last, e]
    · right
      right
      rw [he, searchReads, Lookup.probes, Ticket.loadLog_mem]
      exact ⟨i, hi, rfl, rfl⟩

private theorem size_sum (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem size_product (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.size_le.mp (le_refl a.size)).le
    (Nat.size_le.mp (le_refl b.size)) (Nat.two_pow_pos _)

/-- A linear bound in the bit lengths of the two pointers, row count,
attempt count and total, independent of the numerical PC and old scratch. -/
theorem window_width_le (base n src r : ℕ) (pos : 0 < T) :
    dataWidth (window base n src r T) ≤
      12 + base.size + n.size + src.size + 2 * r.size + 2 * T.size := by
  rw [window_width]
  have cap : (258 : ℕ).size = 9 := by decide
  have ha := size_sum base n
  have hb := size_sum src (r * Nat.clog 2 T)
  have hr := size_product r (Nat.clog 2 T)
  have ht := (Setup.size_self _).trans (clog_le_size pos)
  change max T.size r.size + (max 258 (max (base+n) (src+r*Nat.clog 2 T))).size + 2 ≤ _
  rcases le_total (base+n) (src+r*Nat.clog 2 T) with l | l
  · rw [max_eq_right l]
    rcases le_total 258 (src+r*Nat.clog 2 T) with e | e
    · rw [max_eq_right e]; omega
    · rw [max_eq_left e]; omega
  · rw [max_eq_left l]
    rcases le_total 258 (base+n) with e | e
    · rw [max_eq_right e]; omega
    · rw [max_eq_left e]; omega

#print axioms used_first
#print axioms Execution.first
#print axioms Execution.table_reads
#print axioms window_width_le

end CVPRelease.PickTicket
