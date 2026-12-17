import ExactCVP.ReleasePickTicketCost

/-! # Exact returning path, by induction on the number of available blocks -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted draw word first)
variable {n base src r T t : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}
  {x : Weights.Tape (total A) r}

private theorem exit_path {i : Fin n} {d : Bool} (room : 256 < w.hi) (s : Stopped m i d) :
    ∃ u, Ticket.Path w writes attempts m u 3 [] ∧ Stopped u i d := by
  have off : ¬0 < m 203 := by rw [s.count]; omega
  have wide : bits (m 203) ≤ (w.env 0).width := by rw [s.count]; exact Nat.zero_le _
  exact ⟨_, Ticket.Path.finish (r := r[203]) off room ctrl_mem wide, s.back⟩

/-- On success even the last back edge and the final loop test are real instructions.
No branch of the tail can access another block after this test. -/
private theorem accepted {y : Weights.Tape (total A) (r+1)}
    (b : Bounds w base n src (r+1) (total A)) (e : Ready m base src A i₀ y)
    (f : Ticket.Path w writes (.seq Draw.packText (block compareWord)) m u
      (Draw.ticks (Nat.clog 2 (total A)) + 1) (tagReads src (List.ofFn (y first))))
    (c : Compared w u src (r+1) (total A) (word (y first)) i₀) (yes : word (y first) < total A) :
    ∃ z, Ticket.Path w writes attempts m z (loopTicks A y) (loopReads base src A y) ∧
      Stopped z (draw A i₀ y) (firstAccepted (total A) y).isNone := by
  have on : 0 < m 203 := by rw [e.count]; omega
  have wide : bits (m 203) ≤ (w.env 0).width := by rw [e.count]; exact data_nat b.countBits
  obtain ⟨v, g, hit⟩ := accept_path b (e.toTable.frame b.arrayAway f.frame) c yes
  obtain ⟨z, last, out⟩ := exit_path b.room hit.back
  have path := Ticket.Path.more (r := r[203]) (a := trial) on b.room ctrl_mem wide
    (f.seq g) last
  rw [List.append_nil] at path
  simp only [loopTicks, loopReads, used, stream, draw, firstAccepted, ite_eq_left yes,
    dite_eq_left yes, List.append_nil, searchReads, extraTicks, Option.isNone_some]
  rw [show 3 + 1 * (9 * Nat.clog 2 (total A) + 16) +
        (2 + Ticket.ticks (Weights.cumulative A) (word (y first))) =
      1 + (Draw.ticks (Nat.clog 2 (total A)) + 1 +
        (7 + Ticket.ticks (Weights.cumulative A) (word (y first)))) + 2 + 3 by
        unfold Draw.ticks; omega]
  exact ⟨z, path, out⟩

theorem attempts_path (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Ready m base src A i₀ x) :
    ∃ z, Ticket.Path w writes attempts m z (loopTicks A x) (loopReads base src A x) ∧
      Stopped z (draw A i₀ x) (firstAccepted (total A) x).isNone := by
  induction r generalizing m src with
  | zero =>
    have s : Stopped m i₀ true := ⟨e.count, e.row, e.flag⟩
    simpa only [loopTicks, used, Nat.zero_mul, Nat.add_zero, firstAccepted, extraTicks,
      loopReads, stream, searchReads, draw, List.nil_append, Option.isNone_none] using exit_path b.room s
  | succ r ih =>
    obtain ⟨u, f, c⟩ := read_path pos b e.toCursor e.tape.head
    by_cases valid : word (x first) < total A
    · exact accepted b e f c valid
    obtain ⟨v, g, cur⟩ := reject_path b c valid
    have body := f.seq g
    rw [List.append_nil] at body
    have frame := body.frame.update ctrl_mem 1
    have ready : Ready (v.update ctl 1) base (src + Nat.clog 2 (total A)) A i₀
        (fun i : Fin r => x i.succ) :=
      ⟨e.toTable.frame b.arrayAway frame, cur.back, (e.tape.frame b.tapeAway frame).tail⟩
    obtain ⟨z, rest, out⟩ := ih b.tail ready
    have on : 0 < m 203 := by rw [e.count]; omega
    have wide : bits (m 203) ≤ (w.env 0).width := by rw [e.count]; exact data_nat b.countBits
    have path := Ticket.Path.more (r := r[203]) (a := trial) on b.room ctrl_mem wide body rest
    simp only [loopTicks, loopReads, used, stream, draw, firstAccepted, ite_eq_right valid,
      dite_eq_right valid, List.append_assoc]
    unfold loopTicks loopReads at path
    rw [Nat.succ_mul]
    refine ⟨z, ?_, out⟩
    convert path using 1 <;> try rfl
    unfold Draw.ticks
    omega

#print axioms attempts_path

end CVPRelease.PickTicket
