import ExactCVP.ReleaseTapeRAMBank

/-! # Joint law of two adjacent, physically resident samples -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

structure BankRun (w : Window) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p K L : ℕ)
    (ret : Tape K → Ticket L → LinftySVP.Algorithm.State) : Prop where
  first : TapeRun w P s p K
  second : ∀ t, NextRun w P (tapeOut s t) (p+K) L (ret t)
  call : Call w P s (bankTicks K L) 48 (bankWrites p K L)
    (independent (tapeLaw K) (numberLaw L)) (Function.uncurry ret)
  reads : AtSteps P (bankTicks K L) s (Reads (bankReads p K L))

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {w : Window} {p K L : ℕ} {m : LinftySVP.Algorithm.Memory}
  {ret : Tape K → Ticket L → LinftySVP.Algorithm.State}

/-- There is no need to clear either range. The first interval is never
used as an operand of either call. -/
theorem bank_run (high : 257 < p) (top : p+K+L ≤ w.hi) (wide : L ≤ w.width)
    (args : Args s.mem p K) (len : s.mem 202 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image bankText s.pc)) :
    ∃ ret, BankRun w P s p K L ret := by
  have first := tape_run high (by omega : p+K ≤ w.hi) args live placed.first
  have second (t : Tape K) : ∃ g, NextRun w P (tapeOut s t) (p+K) L g := by
    have nextLen : (tapeOut s t).mem 202 = (L : ℤ) := by
      apply Eq.trans _ len
      apply first.call.frame (tapeLaw_mem t)
      simp only [tapeWrites, descriptors, writerRegs, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, mem_rg]
      omega
    refine next_run (by omega) top wide (first.args t).stop nextLen (first.call.live t) ?_
    rw [first.call.pc]
    exact placed.second
  choose finish hf using second
  refine ⟨finish, first, hf, first.call.pair (fun t => (hf t).call), ?_⟩
  have a : Accesses P s (tapeTicks K) tapeReads (tapeWrites p K) :=
    ⟨first.reads, first.call.writes⟩
  have inc : tapeReads ⊆ bankReads p K L :=
    Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)
  have b (t : Tape K) : Accesses P (tapeOut s t) (3+numberTicks L)
      (bankReads p K L) (bankWrites p K L) := by
    have h := hf t
    have inc' : {201, 202, 208} ⊆ bankReads p K L := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;>
        simp [bankReads, numberReads, tapeReads, descriptors, arguments]
    refine ⟨atSteps_join h.span.run (h.access.mono inc' (Finset.Subset.refl _)).1 ?_,
      writePrefix_mono h.call.writes Finset.subset_union_right⟩
    exact fun n hn u hu ok op fetch i hi =>
      Finset.mem_insert_of_mem (h.next.reads n hn u hu ok op fetch i hi)
  exact (Accesses.branch first.call.law (a.mono inc Finset.subset_union_left) b).1

theorem bank_prefixIn (high : 257 < p) (top : p+K+L ≤ w.hi) (wide : L ≤ w.width)
    (args : Args m p K) (len : m 202 = (L : ℤ)) :
    PrefixIn bankText m (bankTicks K L) (arguments ∪ numberWrites p (K+L)) := by
  rw [← bank_writes]
  rintro P s rfl live placed
  obtain ⟨_, path⟩ := bank_run high top wide args len live placed
  exact path.call.writes

namespace BankRun

variable (path : BankRun w P s p K L ret)
include path

theorem retained (high : 257 < p) (t : Tape K) (a : Ticket L) :
    Resident (ret t a).mem p t :=
  (path.second t).earlier (by omega) le_rfl (path.first.resident t) le_rfl
    ((path.second t).call.physical (numberLaw_mem a))

theorem both (high : 257 < p) (t : Tape K) (b : Tape L) :
    let u := ret t (Draw.ticket b)
    Pilot.B.Tagged u.mem p (List.ofFn t ++ List.ofFn b) ∧
    u.mem 20 = ((Draw.ticket b).val : ℤ) ∧ bits (u.mem 20) ≤ L := by
  intro u
  refine ⟨?_, (path.second t).next.result _⟩
  rw [Pilot.B.drawTagged_append, List.length_ofFn]
  exact ⟨Draw.tagged_ofFn_iff.mpr (path.retained high t _),
    Draw.tagged_ofFn_iff.mpr ((path.second t).next.resident b)⟩

/-- Observe the joint law directly in caller memory after the second return. -/
theorem joint (high : 257 < p) :
    (run P (bankTicks K L) s).map (fun u => (Draw.observe p K u, readTicket L u)) =
      independent (tapeLaw K) (Walk.uniform (Nat.two_pow_pos L)) := by
  apply path.call.observe
  rintro ⟨t, a⟩
  refine Prod.ext ?_ ((path.second t).next.read a)
  funext i
  change decide ((ret t a).mem (p+i.val) = 2) = t i
  rw [path.retained high t a i]
  cases t i <;> decide

/-- In particular the second sample is uniform at every realized first
return, with its real time and peak. No restart from a canonical state occurs. -/
theorem conditional (t : Tape K) :
    (run P (3+numberTicks L) (tapeOut s t)).map (readTicket L) =
      Walk.uniform (Nat.two_pow_pos L) :=
  (path.second t).call.observe _ (path.second t).next.read

end BankRun

theorem bank_segment (high : 257 < p) (args : Args s.mem p K) (len : s.mem 202 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image bankText s.pc)) :
    ∃ ret, BankRun (Draw.tightWindow p (K+L) high) P s p K L ret ∧
      Flow.Segment P s (bankTicks K L) (exits (independent (tapeLaw K) (numberLaw L))
        (Function.uncurry ret) (bankTicks K L)) ∧
      (run P (bankTicks K L) s).map (fun u => (Draw.observe p K u, readTicket L u)) =
        independent (tapeLaw K) (Walk.uniform (Nat.two_pow_pos L)) := by
  obtain ⟨ret, h⟩ := bank_run (w := Draw.tightWindow p (K+L) high)
    high (Nat.add_assoc p K L).le (Nat.le_add_left L K) args len live placed
  exact ⟨ret, h, h.call.segment, h.joint high⟩

end CVPRelease.TapeRAM
