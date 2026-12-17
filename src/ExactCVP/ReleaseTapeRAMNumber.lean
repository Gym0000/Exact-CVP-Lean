import ExactCVP.ReleaseTapeRAMReader

/-! # A uniform integer in register 20 of the running caller -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

abbrev Ticket (L : ℕ) := Fin (2 ^ L)

noncomputable def numberLaw (L : ℕ) : PMF (Ticket L) :=
  Walk.uniform (Nat.two_pow_pos L)

theorem numberLaw_eq (L : ℕ) : numberLaw L = Draw.uniform (Ticket L) := by
  apply PMF.ext
  intro a
  rw [numberLaw, Walk.uniform_apply, Draw.uniform_apply, Fintype.card_fin]

theorem numberLaw_mem {L : ℕ} (a : Ticket L) : a ∈ (numberLaw L).support := by
  rw [numberLaw_eq]
  exact Pilot.B.drawUniform_mem a

/-- Total word decoder, separated from the sparse-state observation. -/
def ticketOfWord (L : ℕ) (v : ℤ) : Fin (Nat.pow 2 L) :=
  ⟨Nat.mod v.toNat (Nat.pow 2 L), Nat.mod_lt _ (Nat.two_pow_pos L)⟩

/-- A total observation of the result. On every return the raw integer word
itself equals the ticket, so no modulo operation is needed on the machine. -/
def readTicket (L : ℕ) (z : LinftySVP.Algorithm.State) : Ticket L :=
  ticketOfWord L (z.mem 20)

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {m : LinftySVP.Algorithm.Memory} {w : Window} {p q L j : ℕ}
  {ret : Ticket L → LinftySVP.Algorithm.State}

structure NumberRun (w : Window) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p L : ℕ)
    (ret : Ticket L → LinftySVP.Algorithm.State) : Prop where
  call : Call w P s (numberTicks L) 30 (numberWrites p L) (numberLaw L) ret
  reads : AtSteps P (numberTicks L) s (Reads (numberReads p L))
  writer : TapeRun w P s p L
  reader : ∀ t : Tape L, Draw.Returned w P p t (tapeOut s t) (ret (Draw.ticket t))

/-- The 30-instruction image first draws, then reads that very tape. Both
phases run in the original caller and incur their actual instruction prices. -/
theorem number_run (high : 257 < p) (top : p + L ≤ w.hi) (wide : L ≤ w.width)
    (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image numberText s.pc)) :
    ∃ ret, NumberRun w P s p L ret := by
  have writer := tape_run high top args live placed.first
  have b := Draw.Bounds.of_high (by omega : 256 < p) top wide
  have input := handoff writer placed
  have law := writer.call.law
  rw [tapeLaw_fair] at law
  obtain ⟨ret, reader, _, exactRun, _⟩ := Draw.pack_after_writer b law input
  rw [← numberLaw_eq] at exactRun
  have entry : Accesses P s (tapeTicks L) tapeReads (tapeWrites p L) :=
    ⟨writer.reads, writer.call.writes⟩
  have access : Accesses P s (numberTicks L) (numberReads p L) (numberWrites p L) := by
    refine Accesses.branch writer.call.law
      (entry.mono Finset.subset_union_left (tape_subset_number p L)) (fun t => ?_)
    exact (reader_access b (input t)).mono Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  refine ⟨ret, ⟨exactRun, ?_, ?_, ?_, ?_, access.2⟩, access.1, writer, reader⟩
  · intro a
    obtain ⟨t, rfl⟩ := (Draw.ticket_bijective L).surjective a
    rw [(reader t).pc, writer.call.pc, Nat.add_assoc]
  · intro a
    obtain ⟨t, rfl⟩ := (Draw.ticket_bijective L).surjective a
    exact (reader t).live
  · intro a
    obtain ⟨t, rfl⟩ := (Draw.ticket_bijective L).surjective a
    have := (reader t).span.time
    have := writer.call.time t
    rw [numberTicks, Nat.mul_add]
    omega
  · refine writer.call.bounds.append writer.call.law ?_
    intro z hz
    obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact (reader t).span.prefix

theorem number_prefixIn (high : 257 < p) (top : p + L ≤ w.hi) (wide : L ≤ w.width)
    (args : Args m p L) :
    PrefixIn numberText m (numberTicks L) (numberWrites p L) := by
  rintro P s rfl live placed
  obtain ⟨_, h⟩ := number_run high top wide args live placed
  exact h.call.writes

namespace NumberRun

variable (h : NumberRun w P s p L ret)
include h

theorem segment :
    Flow.Segment P s (numberTicks L) (exits (Walk.uniform (Nat.two_pow_pos L)) ret (numberTicks L)) :=
  h.call.segment

theorem result (a : Ticket L) :
    (ret a).mem 20 = (a.val : ℤ) ∧ bits ((ret a).mem 20) ≤ L := by
  obtain ⟨t, rfl⟩ := (Draw.ticket_bijective L).surjective a
  have out := (h.reader t).result
  exact ⟨out.value, by simpa only [List.length_ofFn] using out.width⟩

theorem read (a : Ticket L) : readTicket L (ret a) = a := by
  apply Fin.ext
  change ((ret a).mem 20).toNat % 2^L = a.val
  rw [(h.result a).1, Int.toNat_natCast, Nat.mod_eq_of_lt a.isLt]

theorem marginal :
    (run P (numberTicks L) s).map (readTicket L) = Walk.uniform (Nat.two_pow_pos L) :=
  h.call.observe _ h.read

theorem register_law :
    (run P (numberTicks L) s).map (fun z => z.mem 20) =
      (Walk.uniform (Nat.two_pow_pos L)).map (fun a => (a.val : ℤ)) := by
  rw [h.call.law, PMF.map_comp]
  exact congrArg (fun f => (numberLaw L).map f) (funext fun a => (h.result a).1)

theorem register_bound {z : LinftySVP.Algorithm.State}
    (hz : z ∈ (run P (numberTicks L) s).support) :
    0 ≤ z.mem 20 ∧ z.mem 20 < (2 : ℤ)^L ∧ bits (z.mem 20) ≤ L := by
  rw [h.call.law] at hz
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨?_, ?_, (h.result a).2⟩
  · rw [(h.result a).1]
    omega
  · rw [(h.result a).1]
    exact_mod_cast a.isLt

theorem prepared (t : Tape L) : Prepared (ret (Draw.ticket t)).mem p L :=
  (h.writer.args t).frame (h.reader t).frame (by decide) (by decide) (by decide) (by decide)

theorem resident (t : Tape L) : Resident (ret (Draw.ticket t)).mem p t :=
  Draw.tagged_ofFn_iff.mp (h.reader t).result.args.data

theorem joint :
    (run P (numberTicks L) s).map (fun z => (Draw.observe p L z, z.mem 20)) =
      (tapeLaw L).map (fun t => (t, ((Draw.ticket t).val : ℤ))) := by
  rw [h.call.law, numberLaw_eq, ← Draw.fairBits_ticket, ← tapeLaw_fair,
    PMF.map_comp, PMF.map_comp]
  apply congrArg (PMF.map · (tapeLaw L))
  funext t
  simp only [Function.comp_apply, (h.result (Draw.ticket t)).1, Prod.mk.injEq, and_true]
  funext i
  rw [Draw.observe, h.resident t i]
  cases t i <;> decide

theorem earlier {n : ℕ} {t : Tape n} (high : 256 < q) (earlier : q + n ≤ p)
    (old : Resident s.mem q t) (hj : j ≤ numberTicks L) {v : LinftySVP.Algorithm.State}
    (hv : v ∈ (run P j s).support) : Resident v.mem q t :=
  resident_frame high (Or.inl earlier) (h.call.writes.frame _ hj v hv) old

end NumberRun

theorem number_segment (high : 257 < p) (top : p + L ≤ w.hi) (wide : L ≤ w.width)
    (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image numberText s.pc)) :
    ∃ ret, NumberRun w P s p L ret ∧
      Flow.Segment P s (numberTicks L) (exits (Walk.uniform (Nat.two_pow_pos L)) ret (numberTicks L)) ∧
      (run P (numberTicks L) s).map (readTicket L) = Walk.uniform (Nat.two_pow_pos L) := by
  obtain ⟨ret, h⟩ := number_run high top wide args live placed
  exact ⟨ret, h, h.segment, h.marginal⟩

/-- The actual prefix duration and its complete state stay joint with the
independent uniform integer. The base may depend on any earlier randomness. -/
theorem number_after {α : Type} {prior : PMF (Flow.Exit α)} (first : Flow.Segment P s j prior)
    (p : Flow.Exit α → ℕ) (L : ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Args x.state.mem (p x) L ∧
      x.state.halted = false ∧ At P x.state.pc (image numberText x.state.pc)) :
    ∃ finish, Flow.Segment P s (j + numberTicks L)
      (fresh prior (numberLaw L) finish (numberTicks L)) ∧
    ∀ x, ∀ hx : x ∈ prior.support,
      NumberRun (Draw.tightWindow (p x) L (ready x hx).1) P x.state (p x) L (finish x) := by
  have runAt (x) (hx : x ∈ prior.support) := number_run (ready x hx).1
    (w := Draw.tightWindow (p x) L (ready x hx).1) le_rfl le_rfl
    (ready x hx).2.1 (ready x hx).2.2.1 (ready x hx).2.2.2
  let _ : Nonempty LinftySVP.Algorithm.State := ⟨s⟩
  choose! finish hf using runAt
  exact ⟨finish, fresh_segment first (fun x hx => (hf x hx).call.law), hf⟩

end CVPRelease.TapeRAM
