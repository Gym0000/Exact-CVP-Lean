import ExactCVP.ReleasePickTicketText

/-! # Big-endian words and the exact reads of the physical packer -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {w : Window} {src k i j r T : ℕ} {xs : List Bool} {m u : Memory}

theorem pack_cons (b : Bool) (ys : List Bool) :
    Pilot.B.pack (b :: ys) = b.toNat * 2 ^ ys.length + Pilot.B.pack ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [Pilot.B.pack]
  | append_singleton ys a ih =>
    rw [← List.cons_append, Draw.pack_snoc, ih, Draw.pack_snoc, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem pack_word (x : Fin k → Bool) :
    Pilot.B.pack (List.ofFn x) = Weights.Pure.word x := by
  rw [Weights.Pure.word_eq]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, pack_cons, List.length_ofFn, ih, Weights.word]
    cases x 0 <;> simp

/-- At each attempt the caller supplies the still unread consecutive blocks.
In width zero these are empty even if many attempts remain. -/
def TapeAt (m : Memory) (src : ℕ) (x : Weights.Tape T r) : Prop :=
  ∀ i, Pilot.B.Tagged m (src + Nat.clog 2 T * i.val) (List.ofFn (x i))

theorem tapeAt_flat {x : Weights.FlatTape T r}
    (tagged : Pilot.B.Tagged m src (List.ofFn x)) :
    TapeAt m src (T := T) (Weights.blocks x) := by
  intro i
  apply Draw.tagged_ofFn_iff.mpr
  intro j
  unfold Weights.blocks
  rw [Nat.add_assoc, Nat.add_comm _ j.val]
  rw [← Draw.tagged_ofFn_iff.mp tagged]

theorem TapeAt.head {x : Weights.Tape T (r+1)} (h : TapeAt m src x) :
    Pilot.B.Tagged m src (List.ofFn (x Weights.Pure.first)) := by
  simpa [Weights.Pure.first] using h Weights.Pure.first

theorem TapeAt.tail {x : Weights.Tape T (r+1)} (h : TapeAt m src x) :
    TapeAt (T := T) m (src + Nat.clog 2 T) (fun i : Fin r => x i.succ) := by
  intro i
  simpa only [Fin.val_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm (Nat.clog 2 T)]
    using h i.succ

theorem TapeAt.frame {x : Weights.Tape T r} (h : TapeAt m src x)
    (away : ∀ j < r * Nat.clog 2 T, src+j ∉ writes)
    (fr : SameOutside writes m u) : TapeAt u src x := by
  intro i j
  refine (fr _ ?_).trans (h i j)
  rw [Nat.add_assoc]
  apply away
  have hj : j.val < Nat.clog 2 T := by simpa using j.isLt
  have hi := Nat.mul_le_mul_left (Nat.clog 2 T) i.isLt
  rw [Nat.mul_succ, Nat.mul_comm _ r] at hi
  omega

/-- Contents paired with the exact increasing effective addresses. -/
def tagReads : ℕ → List Bool → Ticket.Reads
  | _, [] => []
  | p, b :: bs => (p, Pilot.B.tag b) :: tagReads (p+1) bs

theorem tagReads_addresses (src : ℕ) (xs : List Bool) :
    (tagReads src xs).map Prod.fst = List.range' src xs.length := by
  induction xs generalizing src with
  | nil => rfl
  | cons b bs ih => simp only [tagReads, List.map_cons, ih, List.length_cons, List.range']

private theorem bit_path (b : Draw.Bounds w src xs.length) (h : Draw.Ready m src xs i (j+1))
    (hi : i < xs.length) :
    Ticket.Path w Draw.writes (block Draw.readBit) m (evalBlock Draw.readBit m) 6
      [(src+i, Pilot.B.tag xs[i])] := by
  have f := Ticket.Path.block Draw.readBit (Draw.readBit_safe b h) (Draw.readBit_writes m)
  have obs : Ticket.Path.observations Draw.readBit m = [(src+i, Pilot.B.tag xs[i])] := by
    simp only [Draw.readBit, Ticket.Path.observations, Ticket.observe, Named.Op.lower,
      Op.instruction, bank_address_zero, h.ptr, Int.toNat_natCast, h.cell hi,
      List.append_nil]
  rw [obs] at f
  exact f

theorem scan_path (b : Draw.Bounds w src xs.length) (h : Draw.Ready m src xs i j) :
    ∃ u, Ticket.Path w Draw.writes Draw.scan m u (9*j+3) (tagReads (src+i) (xs.drop i)) ∧
      Draw.OutputAt u src xs := by
  induction j generalizing i m with
  | zero =>
    have endPos : i = xs.length := by simpa using h.split
    rw [endPos, List.drop_length]
    have off : ¬0 < m 22 := by rw [h.rem]; simp
    have wide : bits (m 22) ≤ (w.env 0).width := by rw [h.rem]; exact Nat.zero_le _
    exact ⟨_, Ticket.Path.finish (r := r[22]) off b.room Draw.ctrl_mem wide, h.finish b⟩
  | succ j ih =>
    have hi : i < xs.length := by have := h.split; omega
    have on : 0 < m 22 := by rw [h.rem]; omega
    have wide : bits (m 22) ≤ (w.env 0).width := by
      rw [h.rem]
      have := h.split
      have := b.end_le
      exact address_word (by omega)
    obtain ⟨u, rest, out⟩ := ih ((Draw.readBit_ready b h).transfer b)
    rw [show 9*(j+1)+3 = 1+6+2+(9*j+3) by omega, List.drop_eq_getElem_cons hi, tagReads,
      Nat.add_assoc src i 1]
    exact ⟨u, Ticket.Path.more (r := r[22]) on b.room Draw.ctrl_mem wide (bit_path b h hi)
      rest, out⟩

/-- Includes every tag load, including multiplicity, in the actual placed text. -/
theorem pack_path (b : Draw.Bounds w src xs.length) (e : Draw.InputAt m src xs) :
    ∃ u, Ticket.Path w Draw.writes Draw.packText m u (Draw.ticks xs.length) (tagReads src xs) ∧
      Draw.OutputAt u src xs := by
  have first := Ticket.Path.block Draw.setup (Draw.setup_safe b e) (Draw.setup_writes m)
  obtain ⟨u, tail, out⟩ := scan_path b (Draw.setup_ready b e)
  rw [List.drop_zero, Nat.add_zero] at tail
  rw [show Draw.ticks xs.length = 4+(9*xs.length+3) by unfold Draw.ticks; omega]
  exact ⟨u, first.seq tail, out⟩

#print axioms pack_word
#print axioms tapeAt_flat
#print axioms tagReads
#print axioms pack_path

end CVPRelease.PickTicket
