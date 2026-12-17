import ExactCVP.ReleaseHotFramesContract

/-! # Checked transfers, suspension and reentry on the real stack -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

variable {d : Frame} {m a b u v : Memory} {F H k w n : ℕ} {xs : Rows n}
    {os : Ops} {E : Finset ℕ} {P : Program} {s t : State}

/-- Lift the transfer proof to the same address window as the stack. -/
theorem widen (hi : 258 ≤ H) (h : ScheduleRAM.Checked w os m u E) :
    Checked (win H w) os m u E := by
  refine ⟨?_, h.targets, h.out⟩
  have bound : ((ScheduleRAM.window w).env 0).width ≤ ((win H w).env 0).width := by
    change w + addressBits (max 258 0) + 2 ≤ w + addressBits (max H 0) + 2
    rw [Nat.max_zero, Nat.max_zero]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hi) _) _
  have safe := h.safe
  clear h
  induction os generalizing m with
  | nil => trivial
  | cons op os ih =>
    exact ⟨safe.1, ⟨fun i mem => (safe.2.1.1 i mem).trans_le hi,
      fun z mem => (safe.2.1.2 z mem).trans bound⟩, ih safe.2.2⟩

theorem enter_checked (ok : d.Legal) (h : Entry F m)
    (room : d.limit F ≤ H) (fit : Fits d w m) :
    ∃ a, Checked (win H w) d.enter m a (d.putWrites F) ∧ Start d F m a := by
  have high := h.high
  have up := d.up F
  obtain ⟨u, move, sent⟩ := Transfers.prepare ok.moves fit.source
  have cp : Copied d m u := ⟨move.frame, sent⟩
  have clean : Guest.Clean F u := fun i hi => (cp.high i (by omega)).trans (h.clean i hi)
  obtain ⟨a, put, pushed⟩ := push_checked (W := win H w) ok.valid high
    ((move.frame 212 ok.away).trans h.cursor) room (cp.width ok fit)
  have both : Checked (win H w) d.enter m a (d.putWrites F) :=
    ((widen (H := H) (by omega) move).enlarge Finset.subset_union_left).append
      (put.enlarge Finset.subset_union_right)
  exact ⟨a, both, pushed.entry clean, both.frame, pushed.anchor,
    pushed.parent.trans (cp.high _ (by decide)),
    fun i lo lt => (pushed.prior i lo lt).trans (cp.high _ (by omega)), u, cp, pushed⟩

theorem Frame.Legal.ports_free (ok : d.Legal) {i : ℕ}
    (hi : i = 41 ∨ i = 218 ∨ i = 248) : i ∉ d.takeWrites := by
  rw [Frame.takeWrites, Finset.mem_union, mem_pop, mem_control]
  rintro (m | h | ⟨r, hr, e⟩)
  · rcases hi with rfl | rfl | rfl <;> revert m <;> decide
  · omega
  · have := ok.ports r hr
    omega

/-- Publish 248 before the pop. The intermediate memory carries the
saved link and bank all the way to the indirect loads. -/
theorem leave_checked (ok : d.Legal) (start : Start d F m a)
    (fit : Fits d w m) (wide : addressBits H ≤ w)
    (kept : Protected (d.limit F) a b) (arr : ArrayAt (d.limit F) H k xs b) :
    ∃ v, Checked (win H w) d.leave b v d.takeWrites ∧ Back d F H k m xs v ∧
      v 41 = b 41 ∧ v 218 = b 218 ∧ v 248 = b 248 ∧ ∀ i, 258 ≤ i → v i = b i := by
  have room := arr.le.trans ((Nat.le_add_right ..).trans arr.bound)
  have high := start.entry.high
  have bound : Transfers.bounded cursorCopy w b := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact arr.stop.trans wide
  obtain ⟨u, move, sent⟩ := Transfers.prepare cursor_valid bound
  have eq : u 225 = b 248 := sent _ List.mem_cons_self
  have old (i : ℕ) (lo : 256 ≤ i) := move.frame i (outside lo)
  obtain ⟨y, cp, push⟩ := start.pushed
  have saved := push.keep (b := u) ⟨(old 257 (by decide)).trans kept.anchor,
    fun i lo lt => (old i (by omega)).trans (kept.prior i lo lt)⟩
  have front : bits (u 225) ≤ w := by rw [eq]; exact arr.stop.trans wide
  obtain ⟨v, pop, out⟩ := pop_checked (W := win H w) ok.valid saved room (cp.width ok fit) front
  have both : Checked (win H w) d.leave b v d.takeWrites :=
    ((widen (H := H) (by omega) move).enlarge Finset.subset_union_left).append
      (pop.enlarge Finset.subset_union_right)
  have same (i : ℕ) (lo : 258 ≤ i) : v i = b i :=
    (out.frame i (pop_high lo)).trans (old i (by omega))
  have cnt := both.frame _ (ok.ports_free (.inl rfl))
  have ptr := both.frame _ (ok.ports_free (.inr (.inl rfl)))
  have fin := both.frame _ (ok.ports_free (.inr (.inr rfl)))
  have pub := eq.trans fin.symm
  refine ⟨v, both, ⟨⟨out.parent.trans (cp.high _ (by decide)), ?_⟩,
    arr.keep high cnt ptr fin (fun i l => same i (by omega)),
    out.cursor.trans pub, (out.frame _ (ok.valid.ports (.inr rfl))).trans pub,
    y, cp, ?_⟩, cnt, ptr, fin, same⟩
  · intro i lo lt
    exact (same i (by omega)).trans ((kept.prior i lo (lt.trans (d.up F))).trans
      (start.prior i lo lt))
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    exact out.bank r hr

theorem enter_runs (ok : d.Legal) (h : Entry F m) (room : d.limit F ≤ H)
    (fit : Fits d w m) :
    Runs (win H w) d.put m d.enter.length (d.putWrites F) (Start d F m) ∧
    PrefixIn d.put m d.enter.length (d.putWrites F) := by
  obtain ⟨_, c, result⟩ := enter_checked ok h room fit
  exact ⟨c.exactRun.runs result, c.exactRun.writes⟩

theorem leave_runs (ok : d.Legal) (start : Start d F m a)
    (fit : Fits d w m) (wide : addressBits H ≤ w)
    (kept : Protected (d.limit F) a b) (arr : ArrayAt (d.limit F) H k xs b) :
    Runs (win H w) d.take b d.leave.length d.takeWrites (Back d F H k m xs) ∧
    PrefixIn d.take b d.leave.length d.takeWrites := by
  obtain ⟨_, c, result, _⟩ := leave_checked ok start fit wide kept arr
  exact ⟨c.exactRun.runs result, c.exactRun.writes⟩

/-- Execution of both preambles under arbitrary program placement. -/
theorem enter_placed (ok : d.Legal) (h : Entry F s.mem) (room : d.limit F ≤ H)
    (fit : Fits d w s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (image d.enter)) :
    ∃ t, Paid P d.enter H w (d.putWrites F) s t ∧ Start d F s.mem t.mem := by
  obtain ⟨_, c, result⟩ := enter_checked ok h room fit
  obtain ⟨t, paid, mem⟩ := placed c live here
  exact ⟨t, paid, mem.symm ▸ result⟩

theorem leave_placed (ok : d.Legal) (start : Start d F m a)
    (fit : Fits d w m) (wide : addressBits H ≤ w)
    (kept : Protected (d.limit F) a s.mem) (arr : ArrayAt (d.limit F) H k xs s.mem)
    (live : s.halted = false) (here : Guest.Placed P s.pc (image d.leave)) :
    ∃ t, Paid P d.leave H w d.takeWrites s t ∧ Back d F H k m xs t.mem ∧
      t.mem 41 = s.mem 41 ∧ t.mem 218 = s.mem 218 ∧ t.mem 248 = s.mem 248 ∧
      ∀ i, 258 ≤ i → t.mem i = s.mem i := by
  obtain ⟨_, c, result⟩ := leave_checked ok start fit wide kept arr
  obtain ⟨t, paid, mem⟩ := placed c live here
  exact ⟨t, paid, mem.symm ▸ result⟩

#print axioms enter_checked
#print axioms leave_checked
#print axioms enter_runs
#print axioms leave_runs
#print axioms enter_placed
#print axioms leave_placed

end CVPRelease.HotFrames
