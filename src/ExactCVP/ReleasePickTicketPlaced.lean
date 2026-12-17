import ExactCVP.ReleasePickTicketRuns

/-! # Placed execution and the complete access trace -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

/-- Exact return in the caller's program, with a single state for all price limits. -/
structure Execution (w : Window) (P : Program) (s z : State) (base src : ℕ)
    (A : Fin n → ℕ) (i₀ : Fin n) (x : Weights.FlatTape (total A) r) : Prop
    extends Lookup.Placed w P s z pickText (ticks A x) (budget n (total A) r) writes
      (Result base src A i₀ x) (reads base src A x) where
  bounds : Bounds w base n src r (total A)
  entry : Entry s.mem base src A i₀ x

theorem pick_placed (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Entry s.mem base src A i₀ x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered pickText) s.pc)) :
    ∃ z, Execution w P s z base src A i₀ x := by
  obtain ⟨_, f, out⟩ := pick_path pos b e
  obtain ⟨z, placed⟩ := Lookup.Placed.of_path (post := Result base src A i₀ x)
    f (ticks_le A x) out live code
  exact ⟨z, placed, b, e⟩

theorem reads_addresses (base src : ℕ) (A : Fin n → ℕ) (x : Weights.FlatTape (total A) r) :
    (reads base src A x).map Prod.fst =
      (base+(n-1)) :: (List.range' src (used (total A) (Weights.blocks x) * Nat.clog 2 (total A)) ++
        (searchReads base A (firstAccepted (total A) (Weights.blocks x))).map Prod.fst) := by
  rw [reads, loopReads, List.map_cons, List.map_append, stream_addresses]

theorem reads_length (base src : ℕ) (A : Fin n → ℕ) (x : Weights.FlatTape (total A) r) :
    (reads base src A x).length ≤ 1 + r * Nat.clog 2 (total A) + (Nat.log 2 n + 1) := by
  have hi := (searchReads_bound base A (firstAccepted (total A) (Weights.blocks x))).1
  have := Nat.mul_le_mul_right (Nat.clog 2 (total A)) (used_le (T := total A) (Weights.blocks x))
  rw [← List.length_map (f := Prod.fst), reads_addresses, List.length_cons, List.length_append,
    List.length_range', List.length_map]
  omega

theorem stream_tags {y : Weights.Tape T r} {a : ℕ} {v : ℤ}
    (h : (a,v) ∈ stream T src y) : v = 1 ∨ v = 2 := by
  have tags (p : ℕ) (xs : List Bool) (he : (a,v) ∈ tagReads p xs) : v = 1 ∨ v = 2 := by
    induction xs generalizing p with
    | nil => cases he
    | cons b bs ih =>
      rw [tagReads, List.mem_cons] at he
      rcases he with he | he
      · have hv := congrArg Prod.snd he
        cases b <;> simp [Pilot.B.tag] at hv <;> omega
      · exact ih _ he
  induction r generalizing src with
  | zero => cases h
  | succ r ih =>
    simp only [stream, List.mem_append] at h
    rcases h with h | h
    · exact tags _ _ h
    · split at h
      · cases h
      · exact ih h

/-- Even the values read indirectly are bounded, including the tag 2 for a one bit. -/
theorem reads_bits (b : Bounds w base n src r (total A)) {a : ℕ} {v : ℤ}
    (h : (a, v) ∈ reads base src A x) : bits v ≤ w.width + addressBits w.hi + 2 := by
  rw [reads, loopReads, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h
  · have eq : v = (total A : ℤ) := congrArg Prod.snd h
    rw [eq, Setup.bits_nat]
    have := b.totalBits
    omega
  · rcases stream_tags h with rfl | rfl
    · change 1 ≤ _
      omega
    · change 2 ≤ _
      omega
  · cases k : firstAccepted (total A) (Weights.blocks x) with
    | none => rw [k] at h; cases h
    | some t =>
      rw [k, searchReads, Lookup.probes, Ticket.loadLog_mem] at h
      obtain ⟨i, _, _, rfl⟩ := h
      have ht := (Weights.cumulative_le_total A i).trans_eq (Weights.Pure.total_eq A).symm
      exact (Nat.size_le_size ht).trans (b.totalBits.trans (by omega))

namespace Execution

variable (f : Execution w P s z base src A i₀ x)
include f

theorem resume (extra : ℕ) : run P (ticks A x + extra) s = run P extra z := by
  rw [run_add, f.toPlaced.returned, PMF.pure_bind]

theorem resident {j : ℕ} (hj : j ≤ ticks A x) (hv : v ∈ (run P j s).support) :
    Entry v.mem base src A i₀ x ∧ ∀ a, 220 ≤ a → a < 240 → v.mem a = s.mem a := by
  have fr := f.toPlaced.during hj hv
  refine ⟨f.entry.frame f.bounds fr, fun a lo hi => fr a ?_⟩
  rw [mem_writes]
  omega

theorem no_write {j : ℕ} (hj : j < ticks A x) (hv : v ∈ (run P j s).support)
    (live : v.halted = false) {op : Instr} (fetch : P[v.pc]? = some op)
    {a : ℕ} (high : 256 < a) : writeTarget v.mem op ≠ some a :=
  fun eq => high_out high (f.toPlaced.trace.writes j hj v hv live op fetch _ eq)

theorem loads (a : ℕ) (v : ℤ) :
    Ticket.Loaded P s (ticks A x) a v ↔ (a,v) ∈ reads base src A x :=
  f.toPlaced.trace.loaded_iff a v

/-- Exhaustion has no midpoint probes. The full reserved tape is consumed. -/
theorem exhausted (flag : z.mem 216 = 1) :
    Ticket.Executed P writes s (ticks A x)
      ((base+(n-1), (total A : ℤ)) :: stream (total A) src (Weights.blocks x)) ∧
    used (total A) (Weights.blocks x) = r := by
  have h := f.result.exhausted.mp flag
  simp only [Weights.Pure.word_eq] at h
  have none := (Weights.firstAccepted_none_iff _).mpr h
  have trace := f.toPlaced.trace
  rw [reads, loopReads, Weights.Pure.firstAccepted_eq, none, searchReads, List.append_nil] at trace
  exact ⟨trace, (f.result.on_exhaustion flag).2⟩

/-- Even on success, the only table loads after preparation are a single
binary-search path. The last word can occur in both stages. -/
theorem successful {t : Fin (total A)}
    (ok : firstAccepted (total A) (Weights.blocks x) = some t) :
    Ticket.Executed P writes s (ticks A x)
      ((base+(n-1), (total A : ℤ)) ::
        (stream (total A) src (Weights.blocks x) ++ Lookup.probes base A t.val)) ∧
    (Lookup.probes base A t.val).length ≤ Nat.log 2 n + 1 ∧
    ((Lookup.probes base A t.val).map Prod.fst).Nodup := by
  have trace := f.toPlaced.trace
  rw [reads, loopReads, ok, searchReads] at trace
  exact ⟨trace, Lookup.probes_length .., Lookup.probes_nodup ..⟩

end Execution

#print axioms pick_placed
#print axioms reads_addresses
#print axioms reads_length
#print axioms reads_bits
#print axioms Execution.resident
#print axioms Execution.exhausted
#print axioms Execution.successful

end CVPRelease.PickTicket
