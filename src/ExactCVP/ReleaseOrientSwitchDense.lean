import ExactCVP.ReleaseOrientSwitchSparse

/-! # The local dense stage and its deterministic continuation -/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside transfer transfer_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Request Raw Caps Replies Packet Delivered Folded Paid low finish
  finish_size mem_low pay fold_charge)

variable {m n b k L pc : ℕ} {r : Request m n} {body : Slot} {cap : Caps}
    {P Z : Program} {T : ℕ → ℕ} {s z x y : State} {p : Packet n}
    {ν : PMF (Exit (Replies n))}

/-- This postcondition compares the returned memory directly with the
original caller. The packet may vary with the outcome. Neither the
descriptor nor the top is an instruction parameter. -/
structure RepliesAt (r : Request m n) (body : Slot) (cap : Caps) (s : State)
    (v : Replies n) (x : State) : Prop where
  live : x.halted = false
  site : x.pc = foldPC body s.pc
  kept : Frame r.F s.mem x.mem
  data : ∃ p : Packet n, p.values = v ∧ p.top ≤ cap.top ∧ Delivered r cap.width p x.mem

/-- The only stochastic obligation. No prefix frame is imposed, and
no other entry state or placement occurs in this proposition. -/
abbrev DenseStage (r : Request m n) (body : Slot) (cap : Caps) (Z : Program)
    (T : ℕ → ℕ) (P : Program) (s z : State) (ν : PMF (Exit (Replies n))) :=
  Stage P z cap.cost (r.orders Z T) (RepliesAt r body cap s) ν

/-- The paid interval includes the transfer to the common exit PC. -/
structure Returned (r : Request m n) (body : Slot) (pc b L : ℕ) (p : Packet n)
    (P : Program) (x y : State) : Prop where
  paid : Paid (r.foldWindow b p.top) L P x y (p.ticks m+2) low
  next : y.pc = exitPC body pc
  out : Folded r p y.mem
  fold : ∃ u, Edge.ExactRun (r.foldWindow b p.top) finish x.mem u (p.ticks m) low ∧
    Folded r p u ∧ SameOutside {256} u y.mem

theorem return_placed (a : Raw r x.mem) (d : Delivered r b p x.mem)
    (live : x.halted = false) (atFold : x.pc = foldPC body pc)
    (placed : Placed P pc body) (limit : exitPC body pc ≤ L) :
    ∃ y, Returned r body pc b L p P x y := by
  obtain ⟨v, path, out⟩ := OrientFork.finish_exact a d
  have here : At P x.pc (fragment ctl (lowered finish) x.pc) := atFold.symm ▸ placed.fold
  have le : x.pc+(lowered finish).size ≤ L := by
    rw [atFold, finish_size]
    unfold exitPC sparsePC at limit
    omega
  obtain ⟨u, first, pos, mem⟩ := pay (post := fun w => w = v) path rfl live here le
  rw [atFold, finish_size] at pos
  have back : At P u.pc [.const ctl 1, .jmpPos ctl (exitPC body pc)] := pos.symm ▸ placed.back
  have bank : ctl < (r.foldWindow b p.top).hi := by
    have := a.layout.high.trans d.space
    change 256 < p.top+n
    omega
  have step := Steps.transferSpan first.live back limit bank
  have tr : Paid (r.foldWindow b p.top) L P u (transfer ctl (exitPC body pc) u) 2 {256} :=
    ⟨step, rfl, Build.Trace.edge first.live back (by decide)⟩
  have last : Paid (r.foldWindow b p.top) L P u (transfer ctl (exitPC body pc) u) 2 low :=
    ⟨step, rfl, writePrefix_mono tr.written (by simp [mem_low])⟩
  have folded : Folded r p u.mem := mem.symm ▸ out
  exact ⟨_, first.join last, transfer_pc .., folded.control tr.frame,
    u.mem, mem.symm ▸ path, folded, tr.frame⟩

theorem Returned.pieces (h : Returned r body pc b L p P x y) :
    Runs (r.foldWindow b p.top) finish x.mem (p.ticks m) low
      (fun u => Folded r p u ∧ SameOutside {256} u y.mem) ∧
    PrefixIn finish x.mem (p.ticks m) low ∧ SameOutside low x.mem y.mem := by
  obtain ⟨u, path, result, last⟩ := h.fold
  exact ⟨path.runs ⟨result, last⟩, path.writes, h.paid.frame⟩

/-- Every dense exit is related to the actual input packet, including
the two pointers, and retains its exact elapsed instruction count. -/
structure Continued (r : Request m n) (body : Slot) (cap : Caps) (pc L : ℕ) (P : Program)
    (e : Exit (Replies n)) (u : Exit (Coeff n)) : Prop where
  packet : ∃ p : Packet n, p.values = e.value ∧ p.top ≤ cap.top ∧
    Delivered r cap.width p e.state.mem ∧ Returned r body pc cap.width L p P e.state u.state ∧
    u.ticks = e.ticks + (p.ticks m+2) ∧ u.value = r.combine e.value

theorem continue_at (a : Raw r s.mem) (hi : High r) (h : Routed r body k L P s z)
    (d : DenseStage r body cap Z T P s z ν) (e : Exit (Replies n)) (he : e ∈ ν.support) :
    ∃ u, Continued r body cap s.pc L P e u := by
  have reply := (d.post e he).1
  obtain ⟨p, eq, le, delivered⟩ := reply.data
  obtain ⟨y, ret⟩ := return_placed (reply.kept.raw a hi) delivered reply.live reply.site
    h.placed h.limit
  exact ⟨⟨r.combine e.value, y, e.ticks+(p.ticks m+2)⟩, p, eq, le, delivered, ret, rfl, rfl⟩

/-- A deterministic map on the joint slot exits suffices. In particular,
the fold cannot resample either of the two replies. -/
theorem dense_call (a : Raw r s.mem) (hi : High r) (h : Routed r body k L P s z)
    (large : r.cutoff < r.count) (d : DenseStage r body cap Z T P s z ν) :
    ∃ g : Exit (Replies n) → Exit (Coeff n),
      (∀ e ∈ ν.support, Continued r body cap s.pc L P e (g e)) ∧
      Stage P s (r.denseCost k L cap) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
        (Output r body s) ((ν.map g).map (Exit.after (r.frontTicks+1))) := by
  obtain ⟨g, steps⟩ := Adaptive.select_on ν (Continued r body cap s.pc L P)
    (continue_at a hi h d)
  have big : ¬r.Small := not_le.mpr large
  have next : Stage P z (cap.cost + r.foldCost cap.width cap.top L)
      (r.law Z T) (Output r body s) (ν.map g) := by
    rw [Request.dense_law big]
    apply OrientFork.append_map d r.combine g
    intro e he
    obtain ⟨p, val, le, _, ret, ticks, ans⟩ := (steps e he).packet
    have keep := (d.post e he).1.kept.trans (Frame.of_low ret.paid.frame _)
    have sol := ans.trans (congrArg r.combine val.symm)
    have price := fold_charge r cap.width L le
    exact ⟨p.ticks m+2, ret.paid.ticks price, ticks, ret.paid.span.run, ans,
      ⟨ret.paid.live, ret.next, keep, ret.out.raw, sol.symm ▸ ret.out.result,
        fun small => (big small).elim, fun _ => ⟨p, ret.out, sol⟩⟩, (ret.paid.charge price).time⟩
  exact ⟨g, steps, OrientFork.before next h.paid.span.run
    (h.paid.ticks (r.front_charge k L)) h.charged.time⟩

variable {e : Exit (Replies n)} {u : Exit (Coeff n)}

/-- Equality of the original squared distances keeps the first physical
payload, even when the two pointers and the two coefficients differ. -/
theorem Continued.tie (h : Continued r body cap pc L P e u) {a b : Coeff n}
    (first : e.value.1 = some a) (second : e.value.2 = some b)
    (eq : CVPBase.Distance.squared r.B r.t a = CVPBase.Distance.squared r.B r.t b) :
    ∃ i j : ℕ, e.state.mem ((e.state.mem 222).toNat+1) = (i : ℤ) ∧
      e.state.mem ((e.state.mem 222).toNat+3) = (j : ℤ) ∧
      u.state.mem 216 = 1 ∧ u.state.mem 217 = (i : ℤ) ∧
      OrientFork.read n u.state.mem = a ∧ u.value = a := by
  obtain ⟨p, val, _, d, ret, _, ans⟩ := h.packet
  rw [← val, Packet.values] at first second
  cases l : p.first with
  | none => simp [l, ScoreFold.value] at first
  | some x =>
    cases g : p.second with
    | none => simp [g, ScoreFold.value] at second
    | some y =>
      have hx : x.2 = a := Option.some.inj (by simpa [l, ScoreFold.value] using first)
      have hy : y.2 = b := Option.some.inj (by simpa [g, ScoreFold.value] using second)
      obtain ⟨tag, winner⟩ := ret.out.both_present l g
      rw [hx, hy, eq, ite_eq_right (lt_irrefl _)] at winner
      rw [d.desc, Int.toNat_natCast]
      refine ⟨x.1, y.1, (d.stream.head.payload x l).1, (d.stream.tail.head.payload y g).1,
        tag, winner.1, winner.2, ?_⟩
      rw [ans, ← val, Request.combine, Packet.values, l, g]
      exact (Orient.combine_tie r.B r.t x.2 y.2 (by rw [hx, hy, eq])).trans hx

theorem Continued.both_missing (h : Continued r body cap pc L P e u)
    (absent : e.value = (none, none)) :
    u.state.mem 216 = 0 ∧ u.state.mem 217 = e.state.mem 225 ∧
    u.state.mem 225 = e.state.mem 225 + n ∧ OrientFork.read n u.state.mem = 0 ∧
    u.value = 0 ∧ Guest.Clean (u.state.mem 225).toNat u.state.mem := by
  obtain ⟨p, val, _, d, ret, _, ans⟩ := h.packet
  have pair := val.trans absent
  simp only [Packet.values, ScoreFold.value, Prod.mk.injEq, Option.map_eq_none_iff] at pair
  obtain ⟨l, g⟩ := pair
  obtain ⟨tag, ptr, zero, _⟩ := ret.out.both_missing l g
  refine ⟨tag, ptr.trans d.top.symm, ?_, zero, ?_, ret.out.result.endpoints.2.2.2.2.2.2⟩
  · rw [ret.out.tail, d.top, Nat.cast_add]
  · rw [ans, absent]; rfl

#print axioms return_placed
#print axioms Returned.pieces
#print axioms continue_at
#print axioms dense_call
#print axioms Continued.tie
#print axioms Continued.both_missing

end CVPRelease.OrientSwitch
