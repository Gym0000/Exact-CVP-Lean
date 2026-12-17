import ExactCVP.Base
import ExactCVP.DrawLoop
import ExactCVP.DrawParams
import ExactCVP.DrawReads
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

/-- The deterministic initializer and tagged store also expose the library's
    usual Runs interface. The fair opcode is composed via its PMF law. -/
theorem drawInit_run {w : Window} {m : Memory} {ep L : ℕ}
    (high : 257 < ep) (top : ep+L ≤ w.hi)
    (he : m 206 = (ep : ℤ)) (hx : m 208 = ((ep+L : ℕ) : ℤ)) :
    Runs w (block drawInitOps) m 3 temps (DrawReady ep L) :=
  (drawInit_ok high top he hx).runs

theorem drawStore_run {w : Window} {m : Memory} {ep L : ℕ}
    (high : 257 < ep) (top : ep+(L+1) ≤ w.hi) (h : DrawReady ep (L+1) m) (b : Bool) :
    Runs w (block drawStoreOps) (m.update 23 (if b then 1 else 0)) 4 (temps ∪ rg ep 1)
      (fun u => u ep = tag b ∧ DrawReady (ep+1) L u) :=
  (drawStore_ok high top h b).runs

/-- The state reached for a specified tape, independent of the surrounding code.
    This observation retains all ghost counters and is never executed by the RAM. -/
noncomputable def drawOut {L : ℕ} (s : State) (t : Fin L → Bool) : State :=
  drawLoopOut L (drawExec drawInitOps s) t

/-- Exact duration, actual writes, operand bounds and return values at arbitrary placement. -/
theorem draw_exec {w : Window} {P : Program} {s : State} {ep L : ℕ}
    (high : 257 < ep) (top : ep+L ≤ w.hi) (he : s.mem 206 = (ep : ℤ))
    (hx : s.mem 208 = ((ep+L : ℕ) : ℤ)) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    DrawRun w P s (drawTicks L) (temps ∪ rg ep L) (drawOut (L := L) s) ∧
    ∀ t : Fin L → Bool, (drawOut s t).pc = s.pc+(lowered drawCode).size ∧
      (drawOut s t).halted = false ∧ Tagged (drawOut s t).mem ep (List.ofFn t) := by
  have initAt : At P s.pc (fragment ctl (lowered (block drawInitOps)) s.pc) := placed.first
  have room := drawPlacement_end initAt (by decide)
  obtain ⟨span, writes, pc, ok, ready⟩ :=
    DrawBlock.placed (s := s) (drawInit_ok high top he hx) live initAt room
  let x := drawExec drawInitOps s
  have loopAt : At P x.pc (fragment ctl (lowered drawLoop) x.pc) := by
    rw [show x.pc = s.pc+(lowered (block drawInitOps)).size from pc]
    exact placed.second
  obtain ⟨path, res⟩ := drawLoop_run high top ready ok loopAt
  refine ⟨path.prepend span (writePrefix_mono writes Finset.subset_union_left), fun t => ?_⟩
  obtain ⟨endPC, running, tags⟩ := res t
  rw [pc, Nat.add_assoc] at endPC
  exact ⟨endPC, running, tags⟩

/-- Uniform independent bits in increasing addresses. The bound holds for every
    tape, also when L is zero. No initial values of the scratch or destination
    cells and no additional lower bound on the window width are needed. -/
theorem draw_run {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    run P (drawTicks L) s = (drawUniform (Fin L → Bool)).map (drawOut s) ∧
    ∀ t : Fin L → Bool, (drawOut s t).pc = s.pc+(lowered drawCode).size ∧
      (drawOut s t).halted = false ∧ SameOutside (temps ∪ rg ep L) s.mem (drawOut s t).mem ∧
      Tagged (drawOut s t).mem ep (List.ofFn t) ∧
      (drawOut s t).time ≤ s.time + w.unit P.length * drawTicks L := by
  subst xp
  obtain ⟨path, res⟩ := draw_exec high top he hx live placed
  exact ⟨path.law, fun t => ⟨(res t).1, (res t).2.1, path.frame t, (res t).2.2, path.time t⟩⟩

theorem draw_prefixIn {w : Window} {m : Memory} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : m 206 = (ep : ℤ)) (hx : m 208 = (xp : ℤ)) :
    PrefixIn drawCode m (drawTicks L) (temps ∪ rg ep L) := by
  subst xp
  rintro P s rfl live placed
  exact (draw_exec high top he hx live placed).1.writes

theorem draw_prefixBounds {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    PrefixBounds P s (drawTicks L) w.hi (w.env P.length).width := by
  subst xp
  exact (draw_exec high top he hx live placed).1.bounds

/-- Compose the sample with any further fixed fuel in the very same caller. -/
theorem draw_run_add {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc))
    (fuel : ℕ) :
    run P (drawTicks L + fuel) s =
      (drawUniform (Fin L → Bool)).bind fun t => run P fuel (drawOut s t) := by
  rw [run_add, (draw_run high top len he hx live placed).1, PMF.bind_map]
  rfl

/-- Observing just the written range recovers the exact uniform tape law. -/
theorem draw_read {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    (run P (drawTicks L) s).map (fun u => drawRead ep L u.mem) =
      drawUniform (Fin L → Bool) := by
  obtain ⟨law, res⟩ := draw_run high top len he hx live placed
  have read : (fun u : State => drawRead ep L u.mem) ∘ (drawOut (L := L) s) = id :=
    funext fun t => drawRead_tagged (res t).2.2.2.1
  rw [law, PMF.map_comp, read, PMF.map_id]

theorem drawTagged_append {m : Memory} {ep : ℕ} {xs ys : List Bool} :
    Tagged m ep (xs ++ ys) ↔ Tagged m ep xs ∧ Tagged m (ep+xs.length) ys := by
  induction xs generalizing ep with
  | nil =>
    have nil : Tagged m ep [] := fun i => Fin.elim0 i
    simp [nil]
  | cons b xs ih =>
    rw [List.cons_append, drawTagged_cons, ih, drawTagged_cons, List.length_cons,
      and_assoc, Nat.add_assoc, Nat.add_comm 1]

/-- State observation indexed directly by an offset and a row-major matrix. -/
noncomputable def drawParamOut {k n : ℕ} (s : State) (e : Fin k → Bool)
    (a : Fin k → Fin n → Bool) : State := drawOut s (drawParamEquiv k n (e, a))

/-- The same sample in parameter coordinates. In particular the two inputs of
    the continuation have the product law, including k = 0 and n = 0. -/
theorem draw_run_params {w : Window} {P : Program} {s : State} {ep xp k n : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+(k+k*n))
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    run P (drawTicks (k+k*n)) s =
      ((drawUniform (Fin k → Bool)).bind fun e =>
        (drawUniform (Fin k → Fin n → Bool)).map (drawParamOut s e)) ∧
    ∀ (e : Fin k → Bool) (a : Fin k → Fin n → Bool),
      (drawParamOut s e a).pc = s.pc+(lowered drawCode).size ∧
      (drawParamOut s e a).halted = false ∧
      SameOutside (temps ∪ rg ep (k+k*n)) s.mem (drawParamOut s e a).mem ∧
      Tagged (drawParamOut s e a).mem ep (List.ofFn e) ∧
      Tagged (drawParamOut s e a).mem (ep+k) (flat a) ∧
      (drawParamOut s e a).time ≤ s.time + w.unit P.length * drawTicks (k+k*n) := by
  obtain ⟨law, res⟩ := draw_run high top len he hx live placed
  refine ⟨law.trans (drawUniform_params k n (drawOut s)), fun e a => ?_⟩
  obtain ⟨pc, ok, frame, tags, clock⟩ := res (drawParamEquiv k n (e, a))
  rw [drawParam_list, drawTagged_append, List.length_ofFn] at tags
  exact ⟨pc, ok, frame, tags.1, tags.2, clock⟩

/-- Distribution of the two parameters decoded from the actual output memory. -/
theorem draw_read_params {w : Window} {P : Program} {s : State} {ep xp k n : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+(k+k*n))
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    (run P (drawTicks (k+k*n)) s).map (drawReadParams ep k n) =
      (drawUniform (Fin k → Bool)).bind fun e =>
        (drawUniform (Fin k → Fin n → Bool)).map fun a => (e, a) := by
  have tape := draw_read high top len he hx live placed
  let read := fun u : State => drawRead ep (k+k*n) u.mem
  change (run P (drawTicks (k+k*n)) s).map ((drawParamEquiv k n).symm ∘ read) = _
  rw [← PMF.map_comp, show (run P (drawTicks (k+k*n)) s).map read = _ from tape,
    drawUniform_params k n]
  simp only [Equiv.symm_apply_apply]

/-- At every supported prefix the active instruction belongs to this fragment.
    Even the code before and after the placement may be arbitrary. -/
theorem draw_fetch {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    AtSteps P (drawTicks L) s (fun _ i => i ∈ fragment ctl (lowered drawCode) s.pc) := by
  intro j hj u hu _ i fetch
  refine draw_local_fetch placed ?_ hj hu fetch
  intro Q atQ z hz
  obtain ⟨law, res⟩ := draw_run high top len he hx live atQ
  rw [law] at hz
  obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact (res t).2.1

/-- No executed instruction loads from memory indirectly. Replacing any or
    all destination contents leaves its operands, target and charge unchanged. -/
theorem draw_noRead {w : Window} {P : Program} {s : State} {ep xp L : ℕ}
    (high : 257 < ep) (top : xp ≤ w.hi) (len : xp = ep+L)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (xp : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    AtSteps P (drawTicks L) s (fun m i =>
      (∀ a b, i ≠ .load a b) ∧ ∀ u, SameOutside (rg ep L) m u →
        operands u i = operands m i ∧ writeTarget u i = writeTarget m i ∧
          instructionCost u i = instructionCost m i) := by
  intro j hj u hu running i fetch
  have hi := draw_fetch high top len he hx live placed j hj u hu running i fetch
  exact ⟨(draw_opcode hi high (SameOutside.refl (rg ep L) u.mem)).1,
    fun _ eq => (draw_opcode hi high eq).2⟩

/-- Empty tapes require no coin and no indirect write. -/
theorem draw_zero {w : Window} {P : Program} {s : State} {ep : ℕ}
    (high : 257 < ep) (top : ep ≤ w.hi)
    (he : s.mem 206 = (ep : ℤ)) (hx : s.mem 208 = (ep : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    let z := drawOut (L := 0) s Fin.elim0
    run P 6 s = PMF.pure z ∧ z.pc = s.pc+13 ∧ z.halted = false ∧
      SameOutside temps s.mem z.mem ∧ WritePrefix P s 6 temps ∧
      z.time ≤ s.time + w.unit P.length * 6 := by
  let t : Fin 0 → Bool := Fin.elim0
  obtain ⟨law, res⟩ := draw_run (L := 0) high top rfl he hx live placed
  obtain ⟨pc, ok, fr, _, clock⟩ := res t
  have writes := draw_prefixIn (L := 0) high top rfl he hx P s rfl live placed
  rw [rg_zero, Finset.union_empty] at fr writes
  refine ⟨?_, pc, ok, fr, writes, clock⟩
  have same : drawOut (L := 0) s = Function.const (Fin 0 → Bool) (drawOut s t) := by
    funext b
    exact congrArg (drawOut s) (Subsingleton.elim b t)
  rw [same, PMF.map_const] at law
  exact law

/-- All descriptor registers are disjoint from the sample and the scratch bank. -/
theorem draw_desc_frame {m v : Memory} {u n k Q ep ap xp l r h j out L : ℕ}
    (high : 257 < ep) (fr : SameOutside (temps ∪ rg ep L) m v)
    (hd : desc m u n k Q ep ap xp l r h j out) : desc v u n k Q ep ap xp l r h j out := by
  have reg (i : ℕ) (lo : 200 ≤ i) (hi : i < 256) : v i = m i := by
    apply fr
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  unfold desc
  simp (disch := decide) only [reg]
  exact hd

theorem draw_tail_frame {m v : Memory} {ep xp L : ℕ} {xs : List Bool}
    (high : 257 < ep) (len : xp = ep+L) (fr : SameOutside (temps ∪ rg ep L) m v)
    (xsAt : Tagged m xp xs) : Tagged v xp xs := by
  intro i
  apply Eq.trans _ (xsAt i)
  apply fr
  simp only [Finset.mem_union, mem_temps, mem_rg]
  omega

/-- Controller interface using the descriptor from Base. The suffix at xp can
    hold any tagged input and is available unchanged to the continuation. -/
theorem draw_run_desc {w : Window} {P : Program} {s : State}
    {u n k Q ep ap xp l r h j out : ℕ}
    (hd : desc s.mem u n k Q ep ap xp l r h j out)
    (high : 257 < ep) (matrix : ap = ep+k) (endPt : xp = ap+k*n) (top : xp ≤ w.hi)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawCode) s.pc)) :
    run P (drawTicks (k+k*n)) s =
      ((drawUniform (Fin k → Bool)).bind fun e =>
        (drawUniform (Fin k → Fin n → Bool)).map (drawParamOut s e)) ∧
    ∀ (e : Fin k → Bool) (a : Fin k → Fin n → Bool),
      let z := drawParamOut s e a
      z.pc = s.pc+(lowered drawCode).size ∧ z.halted = false ∧
      SameOutside (temps ∪ rg ep (k+k*n)) s.mem z.mem ∧
      desc z.mem u n k Q ep ap xp l r h j out ∧
      Tagged z.mem ep (List.ofFn e) ∧ Tagged z.mem ap (flat a) ∧
      (∀ xs, Tagged s.mem xp xs → Tagged z.mem xp xs) ∧
      z.time ≤ s.time + w.unit P.length * drawTicks (k+k*n) := by
  have len : xp = ep+(k+k*n) := by rw [endPt, matrix, Nat.add_assoc]
  have ⟨_, _, _, _, _, he, _, hx, _⟩ := hd
  obtain ⟨law, res⟩ := draw_run_params high top len he hx live placed
  refine ⟨law, fun e a => ?_⟩
  obtain ⟨pc, ok, fr, et, atag, clock⟩ := res e a
  exact ⟨pc, ok, fr, draw_desc_frame high fr hd, et, matrix.symm ▸ atag,
    fun _ tags => draw_tail_frame high len fr tags, clock⟩

end Pilot.B
